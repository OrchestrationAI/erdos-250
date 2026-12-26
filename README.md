# Erdős 250 · A proof by partial fractions

[Paper and proof archive](https://doi.org/10.5281/zenodo.25645813) · [Problem statement](https://www.erdosproblems.com/250) · [Research catalogue](https://github.com/OrchestrationAI/mathematics)

For each integer base $b\ge 2$, the sum of $\sigma(n)/b^n$ over the positive integers is irrational. Here $\sigma(n)$ is the sum of the positive divisors of $n$. The proof also identifies a Lambert series with the same limit.

## What to check

Start with `E250.paper_theorem` in `Erdos250.lean`. The specialization `E250.formal_250` uses Mathlib’s divisor function and expresses the base-two result using `HasSum`.

## Reproduce the published proof

Download `Erdos_250_Lean_Zenodo.zip` from [Zenodo](https://zenodo.org/records/25645813) and extract it. With Git and elan installed, enter the directory containing `lakefile.toml` and run

```sh
lake exe cache get
lake build
lake env lean Erdos250.lean
```

The published sources target Lean 4.29.0 and Mathlib v4.29.0. The archive is the reference version for the paper. Any port to a newer toolchain needs its own verification.

## Credits

**Author and contributor** · [C. M. Hong](https://github.com/cm-hong) ([ORCID](https://orcid.org/0009-0008-3012-2822))  
**Research programme** · [OrchestrationAI.com](https://OrchestrationAI.com), Abu Dhabi, UAE  
**Research assistance** · Orchestration AI, Orly AI, Anthropic and OpenAI
