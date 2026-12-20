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

/// The bytes that a reader has produced, or that a writer has consumed, so far.
///
/// This is a logical record: it is defined for every type, and it is constrained only by the
/// specifications of `read` and `write` below (and of the helpers `read_vectored` and
/// `write_vectored`), which append the bytes that they read or write to it.
pub(super) trait History {
    #[logic]
    fn history(&self) -> Seq<u8>;
}

impl<T: ?Sized> History for T {
    #[logic(opaque)]
    fn history(&self) -> Seq<u8> {
        dead
    }
}

extern_spec! {
    mod std {
        mod io {
            trait Read {
                #[ensures((^buf)@.len() == buf@.len())]
                #[ensures(match result {
                    Ok(n) => n@ <= buf@.len()
                        && (^self).history() == (*self).history().concat((^buf)@.subsequence(0, n@)),
                    Err(_) => (^self).history() == (*self).history(),
                })]
                fn read(&mut self, buf: &mut [u8]) -> io::Result<usize>;
            }

            trait Write {
                #[ensures(match result {
                    Ok(n) => n@ <= buf@.len()
                        && (^self).history() == (*self).history().concat(buf@.subsequence(0, n@)),
                    Err(_) => (^self).history() == (*self).history(),
                })]
                fn write(&mut self, buf: &[u8]) -> io::Result<usize>;
            }
        }
    }
}

/// **Bytes leave the buffer in the order in which they entered it.** Whatever the order in which
/// the relay reads from `read` and writes to `write` (`true` for a read, `false` for a write), and
/// whether or not the calls fail, everything that `read` has produced is what `write` has
/// consumed, followed by the contents of the buffer.
#[requires((*read).history() == (*write).history().concat(buffer@))]
#[ensures((^read).history() == (^write).history().concat((^buffer)@))]
pub(super) fn relay<R: Read, W: Write>(
    buffer: &mut RingBuffer,
    read: &mut R,
    write: &mut W,
    steps: &[bool],
) {
    #[invariant((*read).history() == (*write).history().concat(buffer@))]
    for &step in steps {
        if step {
            let _ = buffer.insert(read);
        } else {
            let _ = buffer.remove(write);
        }
    }
}
