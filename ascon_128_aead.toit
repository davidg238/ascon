import math

// Helper class for 64-bit unsigned integer operations, as Toit's standard integers
// have limitations for full 64-bit cryptographic operations.
class U64:
  value_ / int
  
  constructor .value_:
  
  operator + other / U64: return U64 (value_ + other.value_)
  operator - other / U64: return U64 (value_ - other.value_)
  operator ^ other / U64: return U64 (value_ ^ other.value_)
  operator << count / int: return U64 (value_ << count)
  
  // Right rotation (circular shift) for 64-bit integers.
  rotate_right count / int -> U64:
    count %= 64
    if count == 0: return this
    mask := (1 << count) - 1
    rotated_part := (value_ & mask) << (64 - count)
    return U64 ((value_ >> count) | rotated_part)

// Main class for ASCON-128 AEAD Encryption.
class AsconAead128:
  static IV_ / U64 ::= U64 0x00001000808c0001
  
  // Round constants for the Ascon permutation.
  static ROUND_CONSTANTS_ / List ::= [
    U64 0x00000000000000f0, U64 0x00000000000000e1, U64 0x00000000000000d2,
    U64 0x00000000000000c3, U64 0x00000000000000b4, U64 0x00000000000000a5,
    U64 0x0000000000000096, U64 0x0000000000000087, U64 0x0000000000000078,
    U64 0x0000000000000069, U64 0x000000000000005a, U64 0x000000000000004b
  ]
  
  state_ / List // List of 5 U64 objects representing the 320-bit state.
  
  constructor:
    state_ = List 5 --fill=U64 0
    
  // Ascon permutation function.
  p_ round_count / int:
    start_index := 12 - round_count
    for i := start_index to 11:
      // Constant-addition layer (p_C)
      state_[2] = state_[2] ^ ROUND_CONSTANTS_[i]
      
      // Substitution layer (p_S)
      x0 := state_[0].value_
      x1 := state_[1].value_
      x2 := state_[2].value_
      x3 := state_[3].value_
      x4 := state_[4].value_
      
      t0 := x0 ^ x4
      t1 := x1 ^ x2
      t2 := x2 ^ x3
      t3 := x3 ^ t0
      t4 := t1 ^ t3
      
      state_[0] = U64 (x0 ^ t4)
      state_[1] = U64 (x1 ^ t3)
      state_[2] = U64 (x2 ^ t0)
      state_[3] = U64 (x3 ^ t1)
      state_[4] = U64 (x4 ^ t4)
      
      t0 = state_[0].value_
      state_[0] = U64 (t0 ^ (t0 & state_[1].value_))
      
      // Linear diffusion layer (p_L)
      state_[0] = state_[0] ^ state_[0].rotate_right(19) ^ state_[0].rotate_right(28)
      state_[1] = state_[1] ^ state_[1].rotate_right(61) ^ state_[1].rotate_right(39)
      state_[2] = state_[2] ^ state_[2].rotate_right(1) ^ state_[2].rotate_right(6)
      state_[3] = state_[3] ^ state_[3].rotate_right(10) ^ state_[3].rotate_right(17)
      state_[4] = state_[4] ^ state_[4].rotate_right(7) ^ state_[4].rotate_right(41)

  // Main encryption function.
  encrypt key / ByteArray nonce / ByteArray associated_data / ByteArray plaintext / ByteArray -> List:
    assert: key.size == 16
    assert: nonce.size == 16
    
    // Initialization Phase
    k0 := U64.from_bytes_le key[0..8]
    k1 := U64.from_bytes_le key[8..16]
    n0 := U64.from_bytes_le nonce[0..8]
    n1 := U64.from_bytes_le nonce[8..16]
    
    state_[0] = IV_
    state_[1] = k0
    state_[2] = k1
    state_[3] = n0
    state_[4] = n1
    
    p_ 12
    
    state_[3] = state_[3] ^ k0
    state_[4] = state_[4] ^ k1
    
    // Process Associated Data
    if associated_data.size > 0:
      ad_blocks := (associated_data.size + 15) / 16
      for i := 0 to ad_blocks - 2:
        block := associated_data.slice(i * 16, 16)
        state_[0] = state_[0] ^ U64.from_bytes_le(block.slice(0, 8))
        state_[1] = state_[1] ^ U64.from_bytes_le(block.slice(8, 16))
        p_ 8
        
      last_block_len := associated_data.size % 16
      last_block := associated_data.slice(ad_blocks * 16 - 16)
      padded_block := ByteArray (last_block.size + 1)
      padded_block[0..last_block.size] = last_block
      padded_block[last_block.size] = 0x80
      
      // Pad to 16 bytes
      padded_block.resize 16
      
      state_[0] = state_[0] ^ U64.from_bytes_le(padded_block.slice(0, 8))
      state_[1] = state_[1] ^ U64.from_bytes_le(padded_block.slice(8, 16))
      p_ 8
      
    state_[4] = state_[4] ^ (U64 1)
    
    // Process Plaintext
    ciphertext := ByteArray plaintext.size
    pt_blocks := (plaintext.size + 15) / 16
    for i := 0 to pt_blocks - 2:
      block := plaintext.slice(i * 16, 16)
      p0 := U64.from_bytes_le(block.slice(0, 8))
      p1 := U64.from_bytes_le(block.slice(8, 16))
      
      state_[0] = state_[0] ^ p0
      state_[1] = state_[1] ^ p1
      
      ciphertext[i*16..i*16+8] = state_[0].to_bytes_le
      ciphertext[i*16+8..i*16+16] = state_[1].to_bytes_le
      
      p_ 8
      
    last_block_len := plaintext.size % 16
    last_block := plaintext.slice(pt_blocks * 16 - 16)
    padded_block := ByteArray (last_block.size + 1)
    padded_block[0..last_block.size] = last_block
    padded_block[last_block.size] = 0x80
    
    state_[0] = state_[0] ^ U64.from_bytes_le_padded(padded_block.slice(0, min(8, padded_block.size)))
    if padded_block.size > 8:
      state_[1] = state_[1] ^ U64.from_bytes_le_padded(padded_block.slice(8))
    
    ciphertext[pt_blocks * 16 - 16..] = state_[0].to_bytes_le.slice(0, last_block_len)
    
    // Finalization
    state_[2] = state_[2] ^ k0
    state_[3] = state_[3] ^ k1
    
    p_ 12
    
    tag := ByteArray 16
    tag[0..8] = (state_[3] ^ k0).to_bytes_le
    tag[8..16] = (state_[4] ^ k1).to_bytes_le
    
    return [ciphertext, tag]

// Example usage:
main:
  key := ByteArray 16 --fill=0
  nonce := ByteArray 16 --fill=0
  ad := "associated data"
  pt := "plaintext"
  
  aead = AsconAead128
  result := aead.encrypt key nonce ad.to_byte_array pt.to_byte_array
  
  print "Ciphertext: $(result[0])"
  print "Tag: $(result[1])"