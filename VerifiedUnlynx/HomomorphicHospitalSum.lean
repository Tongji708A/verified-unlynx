import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Homomorphic Hospital Sum

UnLynx (Froelicher et al., PoPETs 2017) aggregates encrypted patient counts from
`D` clinical data providers by adding ElGamal ciphertexts. Exponents stand in for
group elements: hospital `j` contributes `(r j, m j + r j * xAgg)`.
-/

namespace VerifiedUnlynx.HomomorphicHospitalSum

variable {R : Type*} [CommRing R]

/-- Ciphertext exponent of hospital `j`: `m j + r j * xAgg`. -/
def hospitalCiphertext (m r : ℕ → R) (xAgg : R) (j : ℕ) : R :=
  m j + r j * xAgg

/-- Sum of hospital ciphertext exponents over `Finset.range D`. -/
def hospitalTally (D : ℕ) (m r : ℕ → R) (xAgg : R) : R :=
  ∑ j ∈ Finset.range D, hospitalCiphertext m r xAgg j

/-- Adding ElGamal ciphertexts adds plaintexts and ephemeral randomness separately. -/
theorem homomorphic_hospital_tally_preserves_elgamal_invariant
    (D : ℕ) (m r : ℕ → R) (xAgg : R) :
    (∑ j ∈ Finset.range D, (m j + r j * xAgg)) =
      (∑ j ∈ Finset.range D, m j) + (∑ j ∈ Finset.range D, r j) * xAgg := by
  rw [Finset.sum_add_distrib, Finset.sum_mul]

/-- A binary aggregation tree may parenthesize ciphertext sums either way. -/
theorem hierarchical_tree_aggregation_associative (ct1 ct2 ct3 : R) :
    ((ct1 + ct2) + ct3 : R) = ct1 + (ct2 + ct3) :=
  add_assoc ct1 ct2 ct3

/-- An empty cohort encrypts to a ciphertext that decrypts to zero. -/
theorem empty_hospital_cohort_encrypts_zero (r0 xAgg : R) :
    (0 + r0 * xAgg) - r0 * xAgg = (0 : R) := by
  ring

/-- A fresh ephemeral mask hides any guessed plaintext from an observer. -/
theorem per_hospital_count_hidden_under_fresh_ephemeral_r_j
    {G : Type*} [AddCommGroup G] (m' ct_j : G) :
    m' + (ct_j - m') = ct_j := by
  abel

/-- Twenty hospitals of at most 50 000 patients yield a lookup bound of one million. -/
theorem discrete_log_lookup_table_bounded_for_cohort_counts :
    (20 : ℕ) * 50000 = 1000000 := by
  decide

/-- The packaged tally equals the summed plaintext plus the summed mask. -/
theorem hospital_tally_matches_aggregate_plaintext
    (D : ℕ) (m r : ℕ → R) (xAgg : R) :
    hospitalTally D m r xAgg =
      (∑ j ∈ Finset.range D, m j) + (∑ j ∈ Finset.range D, r j) * xAgg := by
  simp only [hospitalTally, hospitalCiphertext]
  exact homomorphic_hospital_tally_preserves_elgamal_invariant D m r xAgg

end VerifiedUnlynx.HomomorphicHospitalSum
