#!/usr/bin/env python3
"""Build seed corpora for the sudoers fuzz targets from the fixtures in the repository.

The sudoers snippets used by the unit tests, the compliance tests and the documentation are
mostly Rust string literals, so this extracts every string literal that looks like sudoers
syntax and writes:

- each snippet, and the example sudoers file, to `corpus/sudoers_parse`;
- each line and each fragment of a line, prefixed with parser selector bytes, to
  `corpus/parse_contract` and `corpus/token_length`.

Usage: python3 fuzz/seed_corpus.py [repository root]
"""

import hashlib
import pathlib
import re
import sys

# The number of entries in `PARSERS` and `TOKENISERS` in `src/sudoers/fuzzing.rs`. A selector
# byte is reduced modulo the number of entries, so an overestimate is harmless.
PARSER_COUNT = 34
TOKENISER_COUNT = 17
SELECTORS_PER_FRAGMENT = 3

SOURCES = [
    "src/sudoers/test/mod.rs",
    "src/sudoers/ast.rs",
    "src/sudoers/basic_parser.rs",
    "src/sudoers/tokens.rs",
    "src/defaults/mod.rs",
    "test-framework",
]

DOCUMENTS = ["docs/sudoers.example"]

LOOKS_LIKE_SUDOERS = re.compile(
    r"(ALL|Defaults|_Alias|@include|#include|NOPASSWD|PASSWD|SETENV|CWD|=\s*\(|\w+\s+\w+\s*=)"
)

STRING_LITERAL = re.compile(r'r(#*)"(.*?)"\1|"((?:[^"\\]|\\.)*)"', re.DOTALL)


def unescape(text):
    """Undo the escapes of a (non-raw) Rust string literal."""

    def replace(match):
        escape = match.group(0)
        if escape.startswith("\\u{"):
            return chr(int(escape[3:-1], 16))
        if escape.startswith("\\x"):
            return chr(int(escape[2:], 16))
        if escape.startswith("\\\n"):
            return ""
        return {"\\n": "\n", "\\t": "\t", "\\r": "\r", "\\0": "\0"}.get(escape, escape[1:])

    return re.sub(r"\\u\{[0-9a-fA-F]+\}|\\x[0-9a-fA-F]{2}|\\\n\s*|\\.", replace, text)


def literals(path):
    source = path.read_text(errors="replace")
    for match in STRING_LITERAL.finditer(source):
        if match.group(2) is not None:
            yield match.group(2)
        else:
            yield unescape(match.group(3))


def source_files(root):
    for name in SOURCES:
        path = root / name
        if path.is_dir():
            yield from sorted(path.rglob("*.rs"))
        elif path.exists():
            yield path


def fragments(line):
    """The line itself, and the pieces between separators that the grammar uses."""
    yield line
    for piece in re.split(r"[\s,:=()]+", line):
        if piece:
            yield piece
    for piece in re.split(r"\s*[,:=]\s*", line):
        if piece:
            yield piece


def write(directory, data):
    directory.mkdir(parents=True, exist_ok=True)
    (directory / hashlib.sha1(data).hexdigest()).write_bytes(data)


def selectors(fragment, count):
    digest = hashlib.sha1(fragment).digest()
    return {digest[index] % count for index in range(SELECTORS_PER_FRAGMENT)}


def main():
    root = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
    corpus = root / "fuzz" / "corpus"

    snippets = set()
    for path in source_files(root):
        for literal in literals(path):
            if LOOKS_LIKE_SUDOERS.search(literal):
                snippets.add(literal if literal.endswith("\n") else literal + "\n")
    for name in DOCUMENTS:
        text = (root / name).read_text()
        snippets.add(text)
        snippets.update(line + "\n" for line in text.splitlines() if line.strip())

    pieces = set()
    for snippet in snippets:
        write(corpus / "sudoers_parse", snippet.encode())
        for line in snippet.splitlines():
            pieces.update(fragments(line.strip()))
    pieces.discard("")

    for piece in sorted(pieces):
        data = piece.encode()
        for selector in selectors(data, PARSER_COUNT):
            write(corpus / "parse_contract", bytes([selector]) + data)
        for selector in selectors(data, TOKENISER_COUNT):
            write(corpus / "token_length", bytes([selector]) + data)

    for target in ["sudoers_parse", "parse_contract", "token_length"]:
        count = len(list((corpus / target).iterdir()))
        print(f"{target}: {count} seeds")


if __name__ == "__main__":
    main()
