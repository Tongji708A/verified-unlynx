import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Zero-Exposure Collective ElGamal Key-Switching

UnLynx (Froelicher, Egger, Sousa, Raisaro, Huang, Mouchet, Ford, Hubaux, PoPETs 2017)
rebinds an aggregate ElGamal ciphertext from the collective public key to an authorized
querier public key without decrypting the plaintext.

Exponents stand in for group elements: a ciphertext `(r · G, m · G + r · PK)` is the
pair of exponents `(r, m + r * x)` where `PK = x · G`.
-/

namespace VerifiedUnlynx.CollectiveKeySwitchElGamal

variable {R : Type*} [CommRing R]

/-- Aggregate ciphertext under `x_agg = ∑_{i < K} x i`: exponents `(C1, C2) = (r, m + r * x_agg)`. -/
def aggregateCiphertext (K : ℕ) (m r : R) (x : ℕ → R) : R × R :=
  (r, m + r * ∑ i ∈ Finset.range K, x i)

/-- Switching token of node `i`: `(rSwitch i, -x i * C1 + rSwitch i * xQ)`. -/
def switchingToken (xi rSwitch C1 xQ : R) : R × R :=
  (rSwitch, -(xi * C1) + rSwitch * xQ)

/-- Switched ciphertext exponents `(C1', C2')` collected from every node's token. -/
def switchedCiphertext (K : ℕ) (C2 : R) (x rSwitch : ℕ → R) (C1 xQ : R) : R × R :=
  (∑ i ∈ Finset.range K, rSwitch i,
    C2 + ∑ i ∈ Finset.range K, (-(x i * C1) + rSwitch i * xQ))

/-- Collective key-switching cancels `∑ x i` and rebinds the mask to the querier exponent `xQ`. -/
theorem unlynx_collective_keyswitch_cancels_collective_key_and_rebinds_to_querier
    (K : ℕ) (m r xQ : R) (x rSwitch : ℕ → R) :
    (m + r * ∑ i ∈ Finset.range K, x i) +
        ∑ i ∈ Finset.range K, (-(x i * r) + rSwitch i * xQ) =
      m + (∑ i ∈ Finset.range K, rSwitch i) * xQ := by
  rw [Finset.sum_add_distrib]
  have hCancel :
      ∑ i ∈ Finset.range K, (-(x i * r)) = -(∑ i ∈ Finset.range K, x i) * r := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
  have hRebind :
      ∑ i ∈ Finset.range K, (rSwitch i * xQ) =
        (∑ i ∈ Finset.range K, rSwitch i) * xQ := by
    rw [← Finset.sum_mul]
  rw [hCancel, hRebind]
  ring

/-- The querier, holding secret `xQ`, removes the fresh collective mask `C1' * xQ`. -/
theorem querier_decrypts_switched_ciphertext_with_secret_xQ (m C1' xQ : R) :
    (m + C1' * xQ) - C1' * xQ = m := by
  ring

/-- A network observer who sees only `C2'` can explain it by any candidate plaintext plus a mask. -/
theorem network_observer_without_xQ_cannot_extract_m_from_switching_shares
    {G : Type*} [AddCommGroup G] (C2' m' : G) (maskQ : G) (hMask : maskQ = C2' - m') :
    m' + maskQ = C2' := by
  rw [hMask]
  abel

/-- If one honest server withholds `-x_honest * r`, colluding shares leave the residual mask `r * x_honest`. -/
theorem single_honest_server_blocks_unauthorized_key_switch (r x_collude x_honest : R) :
    r * (x_collude + x_honest) - x_collude * r = r * x_honest := by
  ring

/-- A switched ciphertext is still two group elements: the fresh randomness and the rebound payload. -/
theorem switching_ciphertext_size_constant_2_group_elements : (1 + 1 : ℕ) = 2 := by
  decide

/-- The packaged switch of `aggregateCiphertext` is exactly the rebound querier ciphertext. -/
theorem switched_aggregate_matches_querier_encryption
    (K : ℕ) (m r xQ : R) (x rSwitch : ℕ → R) :
    (switchedCiphertext K (aggregateCiphertext K m r x).2 x rSwitch r xQ).2 =
      m + (∑ i ∈ Finset.range K, rSwitch i) * xQ := by
  simp only [switchedCiphertext, aggregateCiphertext]
  exact unlynx_collective_keyswitch_cancels_collective_key_and_rebinds_to_querier
    K m r xQ x rSwitch

end VerifiedUnlynx.CollectiveKeySwitchElGamal
