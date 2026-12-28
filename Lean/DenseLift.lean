module
public import CliqueMask
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open Transfer

theorem denseLift (hr : 3 ≤ r) (hn : 0 < n) (G : Graph r n) {η δ : ℝ}
    (hd : 0 ≤ δ) (hη : 0 < η) (hk : Fintype.card (Pair r)*(2*δ) ≤ η)
    (ha : amp r*(301*η) ≤ 1)
    (hf : ∀ i x j,i ≠ j → 1-δ ≤ avg (binary G) i x j)
    {T : Table r n} (ht : Transfer.Interior (binary G) T η) :
    ∃ v : Mass r n,(∀ b,0 ≤ v b) ∧ ∀ p : Pair r,∀ a,
      |av (positions p) v a-atPair T p a| ≤ 70*η*atPair (binary G) p a := by
  obtain ⟨z,hz⟩ := signedDensity hr hn ht.1
  let w := fun b => z b-maskG G b
  have hw (p : Pair r) (a : Word r n) :
      av (positions p) w a = atPair T p a-av (positions p) (maskG G) a := by
    rw [← hz];exact avSub _ _ _ _
  have hx (p : Pair r) (a : Word r n) := ht.2 _ (a p.val.1) _ (a p.val.2) p.property.ne
  have hzero (p : Pair r) (a : Word r n) (he : atPair (binary G) p a ≠ 1) :
      atPair (binary G) p a = 0 ∧ atPair T p a = 0 := by
    have hh : atPair (binary G) p a = 0 := by
      simp [atPair,binary] at he ⊢
      exact he
    have h := hx p a
    change _ * atPair (binary G) p a ≤ atPair T p a ∧ atPair T p a ≤ _ * atPair (binary G) p a at h
    rw [hh] at h
    exact ⟨hh,by linarith⟩
  have hu (p : Pair r) (a : Word r n) : |av (positions p) w a| ≤ 301*η := by
    rw [hw]
    by_cases he : atPair (binary G) p a = 1
    · have h := (maskEstimate hr hn G hd hf p a he).trans hk
      have hb : av (positions p) (maskG G) a ≤ 1 :=
        (avLe _ a (w := fun _ => 1) (fun b _ => by unfold maskG;split <;> norm_num)).trans_eq (avConst _ _ _)
      have hc := hx p a
      change _ * atPair (binary G) p a ≤ atPair T p a ∧ atPair T p a ≤ _ * atPair (binary G) p a at hc
      rw [he] at hc
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [(hzero p a he).2,avEq,sum_eq_zero (fun b hb => by simp [maskG,maskZero G p a he b hb])]
    simp;positivity
  have hp (b) := (projBound hr (by positivity) hu b).trans ha
  let v := fun b => if clean G b then 1+proj w b else 0
  refine ⟨v,fun b => ?_,fun p a => ?_⟩
  · unfold v;split
    · linarith [(abs_le.mp (hp b)).1]
    · exact le_rfl
  by_cases he : atPair (binary G) p a = 1
  · let e := fun b => v b-(maskG G b+proj w b)
    have hb (b) : |e b| ≤ 1-maskG G b := by
      by_cases h : clean G b
      · simp [e,v,maskG,h]
      simpa [e,v,maskG,h] using hp b
    have hu' : |av (positions p) e a| ≤ 1-av (positions p) (maskG G) a := by
      rw [← avConst (positions p) a 1,← avSub,avEq,avEq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (((block (positions p) a).card:ℝ)⁻¹))]
      exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => hb b)) (by positivity)
    have hv : av (positions p) e a = av (positions p) v a-atPair T p a := by
      unfold e
      rw [avSub,show av (positions p) (fun b => maskG G b+proj w b) a =
        av (positions p) (maskG G) a+av (positions p) (proj w) a by simp only [avEq,sum_add_distrib,mul_add],
        avProj hr,hw]; ring
    rw [hv] at hu'
    rw [he]
    linarith [(maskEstimate hr hn G hd hf p a he).trans hk]
  obtain ⟨h1,h2⟩ := hzero p a he
  rw [h1,h2,avEq,sum_eq_zero (fun b hb => by simp [v,maskZero G p a he b hb])]
  simp

end Formula
end
end
end Multipartite
