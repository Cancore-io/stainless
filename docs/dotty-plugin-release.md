# `stainless-dotty-plugin` Release Artifact (`CAN-4054`)

`Cancore-io/stainless` builds and attaches the standalone Scala 3 compiler plugin JAR
`stainless-dotty-plugin-<version>.jar` alongside the standalone CLI and `sbt-stainless.zip`
archives in `.github/workflows/stainless-release.yml`.

## Purpose (`prove <-> fuzz` single-source workflow)

The compiler plugin allows downstream verification repositories to compile one Scala model
source against both Stainless formal verification and fuzzing/test runners without maintaining
duplicated source trees.

## Release Checks

1. `sbt -batch -no-colors "print stainless-dotty-plugin/Compile/packageBin"` resolves the assembled JAR path (emitted under `frontends/dotty/target/scala-<version>/`).
2. The workflow copies the built JAR to `stainless-dotty-plugin-${VERSION}.jar`.
3. `scripts/smoke-dotty-plugin.sh` verifies the JAR exists, is non-empty, and contains `plugin.properties` with `pluginClass=stainless.frontends.dotc.StainlessPlugin`.
4. `SHA256SUMS` records the checksum of `stainless-dotty-standalone-*.zip`, `sbt-stainless.zip`, and `stainless-dotty-plugin-${VERSION}.jar`.
5. `gh release create` attaches all archives, the plugin JAR, and `SHA256SUMS`.
