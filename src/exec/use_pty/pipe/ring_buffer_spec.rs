//! Creusot specifications for the ring buffer.
//!
//! This module is only compiled when verifying sudo-rs with Creusot (i.e. under `cfg(creusot)`);
//! it has no effect on normal builds. See `proofs/README.md`.

use super::RingBuffer;
use creusot_std::{invariant::Invariant, prelude::*};
use std::io::{self, Read, Write};

/// The indices of the buffer are in bounds.
impl Invariant for RingBuffer {
    #[logic(open(super), prophetic)]
    fn invariant(self) -> bool {
        pearlite! { self.start@ < RingBuffer::LEN@ && self.len@ <= RingBuffer::LEN@ }
    }
}

/// The contents of the buffer, oldest first: `len` bytes from `start`, wrapping around the end
/// of the storage.
impl View for RingBuffer {
    type ViewTy = Seq<u8>;

    #[logic(open(super))]
    fn view(self) -> Seq<u8> {
        pearlite! {
            let storage = (*self.storage)@;
            let end = self.start@ + self.len@;
            if end <= RingBuffer::LEN@ {
                storage.subsequence(self.start@, end)
            } else {
                storage
                    .subsequence(self.start@, RingBuffer::LEN@)
                    .concat(storage.subsequence(0, end - RingBuffer::LEN@))
            }
        }
    }
}

/// Index `i` of the storage holds one of the bytes of the buffer.
#[logic(open(super))]
pub(super) fn is_filled(buffer: RingBuffer, i: Int) -> bool {
    pearlite! {
        0 <= i && i < RingBuffer::LEN@
            && ((buffer.start@ <= i && i < buffer.start@ + buffer.len@)
                || i < buffer.start@ + buffer.len@ - RingBuffer::LEN@)
    }
}

extern_spec! {
    mod std {
        mod io {
            trait Read {
                #[ensures((^buf)@.len() == buf@.len())]
                #[ensures(match result {
                    Ok(n) => n@ <= buf@.len(),
                    Err(_) => true,
                })]
                fn read(&mut self, buf: &mut [u8]) -> io::Result<usize>;
            }

            trait Write {
                #[ensures(match result {
                    Ok(n) => n@ <= buf@.len(),
                    Err(_) => true,
                })]
                fn write(&mut self, buf: &[u8]) -> io::Result<usize>;
            }
        }
    }
}
