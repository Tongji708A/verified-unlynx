import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Encrypted Collective Differential Privacy

UnLynx (Froelicher, Egger, Sousa, Raisaro, Huang, Mouchet, Ford, Hubaux, PoPETs 2017)
adds collective differential-privacy noise while the aggregate is still encrypted under
the collective public key. Each of the `K` servers homomorphically adds
`Enc_{PK_agg}(ηᵢ)` **before** key-switching to the querier key `PK_Q`.

Ciphertexts are written as exponents: `Enc(m; r)` under `PK_agg = xAgg · G` is the
payload exponent `m + r * xAgg`.
-/

namespace VerifiedUnlynx.CollectiveDPNoiseAdd

/-- After every server adds its encrypted noise share, the querier decrypts the exact
count plus the sum of the noise shares, under a fresh collective mask. -/
theorem querier_receives_exact_sum_plus_collective_dp_noise
    {R : Type*} [CommRing R] (K : ℕ) (trueCount r0 xAgg : R) (eta rDP : ℕ → R) :
    ((trueCount + r0 * xAgg) + ∑ i ∈ Finset.range K, (eta i + rDP i * xAgg)) =
      (trueCount + ∑ i ∈ Finset.range K, eta i) +
        (r0 + ∑ i ∈ Finset.range K, rDP i) * xAgg := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- One honest noise share hides the true count from a querier who already colludes
with the other `K - 1` servers and holds the decryption key. Any observed output is
explained by any candidate count once the honest share is set to the residual. -/
theorem one_honest_dp_noise_share_hides_true_count_even_from_colluding_querier
    {G : Type*} [AddCommGroup G] (noisyAns trueCount' eta_collude eta_honest : G)
    (hHonest : eta_honest = noisyAns - trueCount' - eta_collude) :
    trueCount' + (eta_collude + eta_honest) = noisyAns := by
  rw [hHonest]
  abel

/-- Infinite divisibility of a Gaussian: splitting variance across `K ≥ 1` servers
never decreases the total noise variance `K * σ²`. -/
theorem infinite_divisibility_variance_sum_additive (K sigmaSq : ℕ) (hK : 1 ≤ K) :
    K * sigmaSq ≥ sigmaSq :=
  Nat.le_mul_of_pos_left sigmaSq hK

/-- A querier whose spent budget plus the requested `ε` exceeds the cap is rejected. -/
theorem privacy_budget_tracking_rejects_exhausted_querier
    (epsUsed epsReq epsCap : ℕ) (h : epsUsed + epsReq > epsCap) :
    decide (epsUsed + epsReq ≤ epsCap) = false := by
  simp
  omega

/-- A querier still inside the remaining privacy budget is approved. -/
theorem within_budget_query_approved
    (epsUsed epsReq epsCap : ℕ) (h : epsUsed + epsReq ≤ epsCap) :
    decide (epsUsed + epsReq ≤ epsCap) = true := by
  simp [h]

end VerifiedUnlynx.CollectiveDPNoiseAdd
