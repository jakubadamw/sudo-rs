//! Entry points for fuzzing the sudoers parser.
//!
//! This module is only compiled with `--cfg fuzzing`, which `cargo fuzz` sets for every crate it
//! builds. Normal builds therefore do not see it, and the parser stays private to the crate.
//! The fuzz targets themselves live in the standalone `fuzz/` crate.

use std::marker::PhantomData;
use std::path::Path;

use super::ast::*;
use super::basic_parser::{Parse, Status, Token, parse_lines};
use super::char_stream::CharStream;
use super::tokens::*;

/// Parse a complete sudoers file and run the analysis that `Sudoers::read` runs on it.
///
/// `@include` and `@includedir` directives are dropped before the analysis, so that the fuzzer
/// does not read arbitrary files from the machine it runs on. Returns the number of diagnostics.
pub fn parse_sudoers(text: &str) -> usize {
    let lines = parse_lines::<Sudo>(&mut CharStream::new(text));
    let lines = lines.into_iter().map(|line| match line {
        Ok(Sudo::Include(..) | Sudo::IncludeDir(..)) => Ok(Sudo::LineComment),
        other => other,
    });

    let (_sudoers, diagnostics) = super::analyze(Path::new("/etc/sudoers"), lines);

    diagnostics.len()
}

/// The result of a single call to [Parse::parse].
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Accepted,
    Rejected,
    Fatal(String),
}

/// What a fuzz target can see of a single call to [Parse::parse].
#[derive(Debug)]
pub struct Observation {
    pub outcome: Outcome,
    pub position_before: (usize, usize),
    pub position_after: (usize, usize),
    pub remaining_before: String,
    pub remaining_after: String,
}

/// The rest of the input that `stream` has not consumed yet.
fn remaining(stream: &CharStream) -> String {
    let mut copy = stream.clone();
    let mut text = String::new();
    while let Some(c) = copy.next_if(|_| true) {
        text.push(c);
    }

    text
}

fn observe<T: Parse>(text: &str) -> Observation {
    let mut stream = CharStream::new(text);
    let position_before = stream.get_pos();
    let remaining_before = remaining(&stream);

    let outcome = match T::parse(&mut stream) {
        Ok(_) => Outcome::Accepted,
        Err(Status::Reject) => Outcome::Rejected,
        Err(Status::Fatal(_, message)) => Outcome::Fatal(message),
    };

    Observation {
        outcome,
        position_before,
        position_after: stream.get_pos(),
        remaining_before,
        remaining_after: remaining(&stream),
    }
}

type Parser = fn(&str) -> Observation;

/// Parsers whose implementation of [Parse] should satisfy the LL(1) contract documented in
/// `basic_parser.rs`: a parser that returns `Err(Status::Reject)` has not consumed any input.
pub const PARSERS: &[(&str, Parser)] = &[
    // Tokens.
    ("Username", observe::<Username>),
    ("Hostname", observe::<Hostname>),
    ("DigitsU32", observe::<DigitsU32>),
    ("Numeric", observe::<Numeric>),
    ("AliasName", observe::<AliasName>),
    ("DefaultName", observe::<DefaultName>),
    ("EnvVar", observe::<EnvVar>),
    ("StringParameter", observe::<StringParameter>),
    ("QuotedStringParameter", observe::<QuotedStringParameter>),
    ("QuotedIncludePath", observe::<QuotedIncludePath>),
    ("IncludePath", observe::<IncludePath>),
    ("ChDir", observe::<ChDir>),
    ("Command", observe::<Command>),
    ("SimpleCommand", observe::<SimpleCommand>),
    ("Unquoted<Username>", observe::<Unquoted<Username>>),
    ("Meta<Hostname>", observe::<Meta<Hostname>>),
    ("Meta<Command>", observe::<Meta<Command>>),
    // Non-terminals.
    ("Identifier", observe::<Identifier>),
    ("Meta<Identifier>", observe::<Meta<Identifier>>),
    ("UserSpecifier", observe::<UserSpecifier>),
    ("Meta<UserSpecifier>", observe::<Meta<UserSpecifier>>),
    ("Spec<UserSpecifier>", observe::<Spec<UserSpecifier>>),
    (
        "SpecList<UserSpecifier>",
        observe::<SpecList<UserSpecifier>>,
    ),
    ("SpecList<Hostname>", observe::<SpecList<Hostname>>),
    ("Spec<Command>", observe::<Spec<Command>>),
    ("RunAs", observe::<RunAs>),
    ("CommandSpec", observe::<CommandSpec>),
    (
        "(Option<RunAs>, CommandSpec)",
        observe::<(Option<RunAs>, CommandSpec)>,
    ),
    (
        "(SpecList<Hostname>, Vec<(Option<RunAs>, CommandSpec)>)",
        observe::<(SpecList<Hostname>, Vec<(Option<RunAs>, CommandSpec)>)>,
    ),
    ("Def<Hostname>", observe::<Def<Hostname>>),
    ("Def<UserSpecifier>", observe::<Def<UserSpecifier>>),
    ("Def<Command>", observe::<Def<Command>>),
    ("SettingsModifier", observe::<SettingsModifier>),
    ("Sudo", observe::<Sudo>),
];

/// A token that keeps the raw text accepted by the tokeniser of `T`, without passing it through
/// `T::construct`. This exposes the text that the length limit in `Token::parse` applies to.
struct Raw<T>(String, PhantomData<T>);

impl<T: Token> Token for Raw<T> {
    const MAX_LEN: usize = T::MAX_LEN;

    fn construct(text: String) -> Result<Self, String> {
        Ok(Raw(text, PhantomData))
    }

    fn accept(c: char) -> bool {
        T::accept(c)
    }

    fn accept_1st(c: char) -> bool {
        T::accept_1st(c)
    }

    const ALLOW_ESCAPE: bool = T::ALLOW_ESCAPE;

    fn escaped(c: char) -> bool {
        T::escaped(c)
    }
}

/// The raw text of a token that the tokeniser accepted, together with its declared maximum length.
#[derive(Debug)]
pub struct RawToken {
    pub max_len: usize,
    pub text: String,
}

fn tokenise<T: Token>(text: &str) -> Option<RawToken> {
    let Raw(text, _) = Raw::<T>::parse(&mut CharStream::new(text)).ok()?;

    Some(RawToken {
        max_len: T::MAX_LEN,
        text,
    })
}

type Tokeniser = fn(&str) -> Option<RawToken>;

/// Tokenisers for every [Token] type used by the sudoers grammar.
pub const TOKENISERS: &[(&str, Tokeniser)] = &[
    ("Username", tokenise::<Username>),
    ("Hostname", tokenise::<Hostname>),
    ("DigitsU32", tokenise::<DigitsU32>),
    ("Numeric", tokenise::<Numeric>),
    ("AliasName", tokenise::<AliasName>),
    ("DefaultName", tokenise::<DefaultName>),
    ("EnvVar", tokenise::<EnvVar>),
    ("StringParameter", tokenise::<StringParameter>),
    ("QuotedStringParameter", tokenise::<QuotedStringParameter>),
    ("QuotedIncludePath", tokenise::<QuotedIncludePath>),
    ("IncludePath", tokenise::<IncludePath>),
    ("ChDir", tokenise::<ChDir>),
    ("Command", tokenise::<Command>),
    ("SimpleCommand", tokenise::<SimpleCommand>),
    ("Unquoted<Username>", tokenise::<Unquoted<Username>>),
    ("Meta<Hostname>", tokenise::<Meta<Hostname>>),
    ("Meta<Command>", tokenise::<Meta<Command>>),
];
