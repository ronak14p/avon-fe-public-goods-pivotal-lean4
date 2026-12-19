# Free riding and pivotal taxes at fixed dispersion

Read [the paper](main.pdf) or [its LaTeX source](main.tex). The
[assumption ledger](assumptions.tsv) connects each economic claim to
the corresponding declarations in [PublicGoods.lean](PublicGoods.lean).
All Lean declarations use the namespace `PublicGoods`.

## Results and scope

Write n for population size, normalize the mean value to one and fix
the exact range d between zero and one. For an endowed public project
with per-person refund c, put r = (n−1)|1−c|. The worst pivotal tax as a
fraction of the best gross alternative is

    max over 1 ≤ k < n of k max((n−k)d/n − r, 0) / (n max(1,c)).

It peaks at c = 1 with share d floor(n²/4)/n². Each candidate bill has
a two-value witness. The Clarke result measures participation relative
to zero. Exiting does not guarantee a refund. Construction uses the
initial endowment and any pivotal taxes are additional revenue.

For benefits 2vᵢq and cost q², voluntary output is the largest value.
The minimum attainable output is 1+d/n against an optimum of n. The
paper also fixes the peak and derives an exact joint envelope with
at most three valuation levels. These conditional formulas are the
research contribution. The package makes no claim of bibliographic
priority or independent referee acceptance.

The BBV results use normal demand schedules. They establish existence,
uniqueness and exact crowding out for eligible contributor taxes and
transfers. Individual gifts in the separate quasilinear service model
can have multiple equilibria. The two settings share no uniqueness
assumption.

## Reproduction

Use Bash, GNU coreutils, Git, Python 3.11 or newer, Lean 4.33.1,
Mathlib v4.33.1, Tectonic 0.17.0 with its cached TeX bundle, and
Poppler pdfinfo. The reference build used Python 3.14.8. Run from the
package directory.

```bash
sha256sum --check SHA256SUMS.txt
./build.sh
./clean-check.sh
```

The first command checks the distributed files before regeneration.
The build links the adjacent pinned package cache if the local link
is missing. For a relocated copy, set PUBLIC_GOODS_PACKAGES to an
absolute path to a prepared Lake packages directory. Every dependency
revision is checked against [the lockfile](lake-manifest.json).
The build invokes the compiler through Lake with warnings treated as
errors. It compiles only the local module and does not update dependencies.
Tectonic runs in cached deterministic mode with a fixed source epoch.
PDF byte identity assumes the same compiler, fonts and TeX bundle.

The [clean check](clean-check.sh) begins in a new directory with only
the inputs, links the pinned dependencies and compares all regenerated
outputs, including the checksum manifest, byte for byte. Its temporary
directory is removed on exit. The manifest covers 16 files and excludes
itself and local build state.

## Evidence

* [Audit.lean](Audit.lean) queries all 63 explicitly named declarations,
  including 39 theorems. [audit.py](audit.py) validates the order,
  coverage and dependency allowlist in [axioms.txt](axioms.txt).
* [verify.py](verify.py) uses integer and rational arithmetic. It
  recomputes taxes by deletion, checks unilateral deviations, enumerates
  active sets and constructs extremizers. See [verification.txt](verification.txt).
* [build.sh](build.sh) checks the typesetting log and page count before
  producing [SHA256SUMS.txt](SHA256SUMS.txt).

The paper identifies the rounding steps and examples handled in
ordinary mathematics. The Lean maximum ranges over all admissible
integers. Its proof supplies witnesses without numerical optimization.
