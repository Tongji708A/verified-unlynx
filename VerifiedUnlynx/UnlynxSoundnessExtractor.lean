import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# UnLynx soundness extractor

Three protocol failures, plus the range-proof bound that blocks the second:

* dropping every switching mask `rSwitch_i · PK_Q` (the case `rSwitch_i = 0`)
  lets a passive network observer recover the aggregate plaintext;
* a hospital count outside the ZK range `[0, maxHospitalPatients]` poisons the study total;
* differential-privacy noise `η = 0` lets two cohort queries isolate one patient's bit.
-/

namespace VerifiedUnlynx.UnlynxSoundnessExtractor

/-- Maximum patients one hospital may contribute under the UnLynx range proof. -/
def maxHospitalPatients : ℕ := 1000

/-- Hospital 0's plaintext when the range proof is not checked. -/
def m_rogue : ℕ := 9999999

/-- Servers that emit the raw share `-x_i · r` and omit `rSwitch_i · PK_Q` leave
`(m + r * xAgg) + (-xAgg * r)`, which any eavesdropper reduces to `m` with no `xQ`. -/
theorem unblinded_keyswitch_with_zero_rSwitch_exposes_plaintext_m_to_anyone
    {R : Type*} [CommRing R] (m r xAgg : R) :
    (m + r * xAgg) + (-xAgg * r) = m := by
  ring

/-- One out-of-range hospital count plus an honest remainder already exceeds
three hospitals each bounded by `maxHospitalPatients`. -/
theorem unchecked_malicious_hospital_out_of_range_count_poisons_study :
    m_rogue + 42 > 3 * maxHospitalPatients := by
  decide

/-- Two exact (`η = 0`) queries, one on `Cohort ∪ {Alice}` and one on `Cohort`,
differ by Alice's sensitive bit. -/
theorem zero_dp_noise_enables_two_query_cohort_differencing_attack
    (count_S aliceHIV : ℤ) :
    (count_S + aliceHIV) - count_S = aliceHIV := by
  ring

/-- A per-hospital ZK bound `m j ≤ B` caps the cohort sum by `|S| * B`. -/
theorem zk_range_bound_caps_total_cohort_at_D_times_B
    {ι : Type*} (S : Finset ι) (m : ι → ℕ) (B : ℕ)
    (h : ∀ j ∈ S, m j ≤ B) :
    ∑ j ∈ S, m j ≤ S.card * B :=
  calc
    ∑ j ∈ S, m j ≤ ∑ _j ∈ S, B := Finset.sum_le_sum (fun j hj => h j hj)
    _ = S.card * B := by simp

end VerifiedUnlynx.UnlynxSoundnessExtractor
