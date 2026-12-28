module
public import Missing
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open Transfer

theorem signedDensity (hr : 3 ≤ r) (hn : 0 < n) {T : Table r n} (ht : Regular T) :
    ∃ z : Mass r n,∀ p : Pair r,∀ a,av (positions p) z a = atPair T p a := by
  obtain ⟨w,hw⟩ := signedJ hr hn ht
  let z := fun a : Word r n => ∑ u : J r n,if a = u.val then w u else 0
  refine ⟨fun a => (n:ℝ)^(r-2)*z a,fun p a => ?_⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [positions,avPair hr hn _ a _ _ p.property.ne,atPair,← hw _ _ _ _ p.property.ne]
  unfold pair
  simp only [← mul_ite_zero,← mul_sum,inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]
  unfold z
  have dist (P : Prop) [Decidable P] (f : J r n → ℝ) :
      (if P then ∑ u,f u else 0) = ∑ u,if P then f u else 0 := by by_cases h : P <;> simp [h]
  simp only [dist]
  rw [sum_comm]
  unfold marginalJ
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single_of_mem u.val (mem_univ _)]
  · simp
  intro b _ hb
  simp [hb]

def clean (G : Graph r n) (a : Word r n) := ∀ p : Pair r,atPair (binary G) p a = 1
def maskG (G : Graph r n) (a : Word r n) : ℝ := if clean G a then 1 else 0

theorem maskEstimate (hr : 3 ≤ r) (hn : 0 < n) (G : Graph r n) {δ : ℝ} (hd : 0 ≤ δ)
    (hf : ∀ i x j,i ≠ j → 1-δ ≤ avg (binary G) i x j)
    (p : Pair r) (a : Word r n) (he : atPair (binary G) p a = 1) :
    1-av (positions p) (maskG G) a ≤ Fintype.card (Pair r)*(2*δ) := by
  rw [← avConst (positions p) a 1,← avSub]
  refine (avLe _ _ ?_).trans (missingPair hr hn _ hd hf p a he)
  intro b _
  have hu (q : Pair r) (_ : q ∈ univ) : 0 ≤ absent (binary G) q b :=
    sub_nonneg.mpr ((binary G).bounds _ _ _ _).2
  unfold maskG
  split
  · rw [sub_self];exact sum_nonneg hu
  next h =>
    unfold clean at h
    push Not at h
    obtain ⟨q,hq⟩ := h
    refine le_trans ?_ (single_le_sum hu (mem_univ q))
    unfold absent
    simp [atPair,binary] at hq ⊢
    simp [hq]

theorem maskZero (G : Graph r n) (p : Pair r) (a : Word r n)
    (he : atPair (binary G) p a ≠ 1) (b : Word r n) (hb : b ∈ block (positions p) a) :
    ¬clean G b := fun h => he ((atSupported _ _ a b hb).symm.trans (h p))

end Formula
end
end
end Multipartite
