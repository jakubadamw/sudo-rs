# sudo-rs only builds on Linux and FreeBSD. This image lets the fuzz targets run on other hosts:
#
#   docker build -t sudo-rs-fuzz fuzz
#   docker run --rm -it -v "$PWD":/src -w /src/fuzz sudo-rs-fuzz cargo fuzz run sudoers_parse
FROM rust:bookworm

RUN apt-get update \
    && apt-get install -y --no-install-recommends libpam0g-dev \
    && rm -rf /var/lib/apt/lists/*

RUN rustup toolchain install nightly --profile minimal \
    && rustup default nightly \
    && cargo install cargo-fuzz --version 0.13.2 --locked
