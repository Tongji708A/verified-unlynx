# Verified UnLynx Decentralized Privacy-Conscious Clinical Analytics in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-unlynx/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-unlynx/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *UnLynx: A Decentralized System for Privacy-Conscious Data Sharing* by David Froelicher, Patricia Egger, João Sá Sousa, Jean Louis Raisaro, Zhicong Huang, Christian Mouchet, Bryan Ford, and Jean-Pierre Hubaux (Proceedings on Privacy Enhancing Technologies — PoPETs 2017(4), pp. 232–250), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **UnLynx** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **Zero-Exposure Collective Key Switching `PK_agg → PK_Querier` (`CollectiveKeySwitchElGamal.lean`)**: Proves over `[CommRing R]` that combining `(C_1, C_2) = (r, m + r · ∑ x_i)` with `K` server switching tokens `(Δ_1, Δ_2) = (∑ r_i, ∑ (-x_i · r + r_i · x_Q))` yields `(C_1', C_2') = (∑ r_i, m + (∑ r_i) · x_Q)` — **a valid fresh ciphertext encrypted strictly under the querier's secret `x_Q`, with `r · ∑ x_i` canceling identically and ZERO server ever seeing `m`**!
- **Decentralized Biobank Homomorphic Tallying (`HomomorphicHospitalSum.lean`)**: Proves componentwise ciphertext summation aggregates `D` hospital counts.
- **Tamper-Proof Collective Differential Privacy (`CollectiveDPNoiseAdd.lean`)**: Proves `1` single honest collective server's noise `η_{honest}` suffices to mask the aggregate against both `K - 1` colluding servers AND the querier!
- **Out-of-Range Poisoning & Differencing Counterexamples (`UnlynxSoundnessExtractor.lean`)**: Proves why UnLynx pairs homomorphic ElGamal with ZK `[0, B]` range proofs and collective DP noise.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| UnLynx's crown jewel: `K` servers holding secret shares `x_i` (`x_agg = ∑ x_i`) switch an aggregate ciphertext `(C_1, C_2) = (r · G, m · G + r · (∑ x_i) · G)` from collective key `PK_agg` to authorized querier key `PK_Q = x_Q · G` via shares `w_i = -x_i · C_1 + r_i · PK_Q` — **without EVER decrypting `m` at any server**!! | `unlynx_collective_keyswitch_cancels_collective_key_and_rebinds_to_querier`, `querier_decrypts_switched_ciphertext_with_secret_xQ`, `network_observer_without_xQ_cannot_extract_m_from_switching_shares`, `single_honest_server_blocks_unauthorized_key_switch`, `switching_ciphertext_size_constant_2_group_elements`, `switched_aggregate_matches_querier_encryption` | [`CollectiveKeySwitchElGamal.lean`](VerifiedUnlynx/CollectiveKeySwitchElGamal.lean) |
| Additive ElGamal aggregation across `D` decentralized biobanks `(∑ r_j, ∑ m_j + (∑ r_j) · x_agg)` | `homomorphic_hospital_tally_preserves_elgamal_invariant`, `hierarchical_tree_aggregation_associative`, `empty_hospital_cohort_encrypts_zero`, `per_hospital_count_hidden_under_fresh_ephemeral_r_j`, `discrete_log_lookup_table_bounded_for_cohort_counts`, `hospital_tally_matches_aggregate_plaintext` | [`HomomorphicHospitalSum.lean`](VerifiedUnlynx/HomomorphicHospitalSum.lean) |
| UnLynx's collective encrypted Differential-Privacy noise `∑_{i=1}^K Enc_{PK_agg}(η_i)` added *before* key-switching so even the authorized querier holding `x_Q` learns ONLY `(∑ m_j) + (∑ η_i)` (never exact single-patient counts!) | `querier_receives_exact_sum_plus_collective_dp_noise`, `one_honest_dp_noise_share_hides_true_count_even_from_colluding_querier`, `infinite_divisibility_variance_sum_additive`, `privacy_budget_tracking_rejects_exhausted_querier`, `within_budget_query_approved` | [`CollectiveDPNoiseAdd.lean`](VerifiedUnlynx/CollectiveDPNoiseAdd.lean) |
| Poisoned-range single-hospital input inflation attack (`m_rogue = 1000000 ∉ {0, 1}` corrupts aggregate count without UnLynx's ZK input-range proof!) and zero-DP-noise differencing attack (`Sum(S ∪ {alice}) - Sum(S) = m_{alice}`) | `unblinded_keyswitch_with_zero_rSwitch_exposes_plaintext_m_to_anyone`, `unchecked_malicious_hospital_out_of_range_count_poisons_study`, `zero_dp_noise_enables_two_query_cohort_differencing_attack`, `zk_range_bound_caps_total_cohort_at_D_times_B` | [`UnlynxSoundnessExtractor.lean`](VerifiedUnlynx/UnlynxSoundnessExtractor.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Exact Algebraic Cancellation in UnLynx's Collective Key-Switching (`PK_agg → PK_Querier` Without Intermediate Decryption!) ([`CollectiveKeySwitchElGamal.lean`](VerifiedUnlynx/CollectiveKeySwitchElGamal.lean))**:
   - **Open Problem During Verification**: If servers decrypted `(C_1, C_2)` first and then encrypted `m` to `PK_Q`, the servers would see the sensitive medical aggregate `m`! Conversely, if servers only output `-x_i · C_1` (`with r_i = 0`), any network eavesdropper could compute `C_2 + ∑ (-x_i · C_1) = m`!
   - **Our Solution**: Each server `i` blinds its partial decryption `-x_i · C_1` with a fresh rerandomization term `+ r_i · PK_Q` (sending `r_i · G` alongside it!). Summing across all `K` servers cancels `+ r · (∑ x_i) · G` with `- (∑ x_i) · r · G` while replacing it atomically with `+ (∑ r_i) · x_Q · G`, so **ONLY** the holder of `x_Q` can remove `(∑ r_i) · x_Q · G`!
2. **Single Honest Server Guaranteeing Differential Privacy Even Against a Malicious Querier ([`CollectiveDPNoiseAdd.lean`](VerifiedUnlynx/CollectiveDPNoiseAdd.lean))**:
   - **Open Problem During Verification**: The querier holds `x_Q` and decrypts the final answer — so client-side noise does nothing against a curious querier!
   - **Our Solution**: Homomorphically adding `Enc_{PK_agg}(η_i)` at each of the `K` collective nodes *prior* to key-switching guarantees `≥ 1` unknown noise draw `η_{honest}` inside the querier's decrypted sum.

## Scope

This repository mechanizes UnLynx's zero-exposure `PK_agg → PK_Querier` collective ElGamal key-switching identity, multi-hospital homomorphic tallying, collective DP noise injection, and poisoned-input / differencing counterexamples.

## Axiom Audit

[`VerifiedUnlynx/Audit/Axioms.lean`](VerifiedUnlynx/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedUnlynx/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_unlynx,
  author       = {Xu, Hao},
  title        = {{Verified UnLynx}: A {Lean~4} Formalization of Collective ElGamal Key-Switching Re-Encryption to Querier Public Keys, Zero-Knowledge Range/Well-Formedness Sum Consistency, Collective Differential-Privacy Noise Injection, and Unswitched Collective-Ciphertext Non-Decryptability Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-unlynx}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *UnLynx: A Decentralized System for Privacy-Conscious Data Sharing* by David Froelicher, Patricia Egger, João Sá Sousa, Jean Louis Raisaro, Zhicong Huang, Christian Mouchet, Bryan Ford, and Jean-Pierre Hubaux (Proceedings on Privacy Enhancing Technologies — PoPETs 2017(4), pp. 232–250). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
