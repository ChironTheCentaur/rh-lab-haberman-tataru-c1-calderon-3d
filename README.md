# Haberman-Tataru (2013) Global 3D C^1 Calderon Uniqueness from Weak H^1 DtN Data in Lean 4

Standalone Lean 4 (v4.36.0) + Mathlib formalization of Haberman-Tataru (2013) Theorem 1.1: global 3D C^1 Calderon uniqueness directly from weak H^1(Q_L) DtN data (zero second derivatives, zero Holder exponent alpha > 0, zero smallness) via averaged Bourgain X_{zeta,tau}^{1/2} spaces, together with an explicit strict-separation witness gamma in C^1 \ union_{alpha > 0} C^{1,alpha}.

## Verified Compared Theorems (`Palomar.Challenge` / `Palomar.Solution`)

- `HabermanTataruC1Calderon3DChallenge.exists_unique_weakIsoDirichletLift`
- `HabermanTataruC1Calderon3DChallenge.embH1_mem_H10Box3_of_C1_compact_support`
- `HabermanTataruC1Calderon3DChallenge.haberman_tataru_c1_calderon_3D_H1`
- `HabermanTataruC1Calderon3DChallenge.haberman_tataru_c1_strict_separation_witness_3D`

## Verification

Built and audited under Lean `4.36.0` and Mathlib `v4.36.0` (`337` `MathlibExt` modules, zero `sorry`, strictly standard axioms `{propext, Classical.choice, Quot.sound}`):

```bash
python3 check.py
lake build Palomar.Challenge
```

## License & Attribution

Original work Copyright 2026 Skyler Niedzielski, licensed under the Apache License, Version 2.0 (`LICENSE`).
Upstream helper modules from `facebookresearch/atlas-lean` retain their original Apache-2.0 notices (`NOTICE`, `LICENSE.atlas`).
