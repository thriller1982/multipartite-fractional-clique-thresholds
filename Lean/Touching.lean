module
public import SupportPrice
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def fullTable (r n : ℕ) : Table r n where
  val _ _ _ _ := 1
  symm _ _ _ _ := rfl
  bounds _ _ _ _ := ⟨zero_le_one,le_rfl⟩

theorem boundaryPrice (hr : 3 ≤ r) (hn : 0 < n) {T : Table r n}
    (ht : Regular T) (hb : ¬Representable T) :
    ∃ (X : Table r n) (c : Double r n → ℝ), Regular X ∧ Representable X ∧
      (∀ i x j y,0 < X.val i x j y ∧ T.val i x j y ≤ X.val i x j y) ∧
      (∀ a,0 ≤ wordPrice c a) ∧ 0 < ∑ b,c b ∧ (∑ b,c b*entry X b) = 0 := by
  obtain ⟨c,hc,hpos,hneg,hcomp⟩ := minimizingPrice hr hn ht hb
  let A := ∑ b,c b
  let B := ∑ b,c b*entry T b
  have ha : 0 < A := hpos
  have hb' : B < 0 := hneg
  have hp : 0 < A-B := by linarith
  let s := -B/(A-B)
  have hs : 0 < s := div_pos (by linarith) hp
  have he : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.le,(div_le_one hp).mpr (by linarith)⟩
  let X := blend T (fullTable r n) s he
  have evalX (y : Double r n → ℝ) :
      ∑ b,y b*entry X b = (A*(∑ b,y b*entry T b)-B*(∑ b,y b))/(A-B) := by
    have h (b) : y b*entry X b = (1-s)*(y b*entry T b)+s*y b := by
      simp only [entry,X,blend,fullTable];ring
    simp_rw [h]
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    unfold s
    field_simp;ring
  refine ⟨X,c,?_,?_,?_,hc,hpos,?_⟩
  · intro i x j k hij hik
    unfold X
    rw [blendAvg,blendAvg,ht _ _ _ _ hij hik]
    rfl
  · by_contra hbad
    obtain ⟨y,hy,hn'⟩ := wordSeparation hr hbad
    rw [evalX] at hn'
    apply hn'.not_ge
    apply div_nonneg _ hp.le
    rw [sub_nonneg,mul_comm A]
    exact hcomp y hy
  · intro i x j y
    simp only [X,blend,fullTable]
    have h := T.bounds i x j y
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr he.2) h.1]
    · nlinarith [mul_le_mul_of_nonneg_left h.2 hs.le]
  rw [evalX]
  change (A*B-B*A)/(A-B) = 0
  ring

theorem nearBoundary (hr : 3 ≤ r) {p : ℝ} (hp : 0 ≤ p) (h : p < threshold r) :
    ∃ n : ℕ, 0 < n ∧ ∃ (X : Table r n) (c : Double r n → ℝ),
      Regular X ∧ Representable X ∧ (∀ i x j y,0 < X.val i x j y) ∧
      (∀ i x j,i ≠ j → p ≤ avg X i x j) ∧
      (∀ a,0 ≤ wordPrice c a) ∧ 0 < ∑ b,c b ∧ (∑ b,c b*entry X b) = 0 := by
  obtain ⟨n,hn⟩ : ∃ n,p < ratio r n := by
    by_contra! h0
    exact h.not_ge (threshold_le hr h0)
  have hn' : 0 < n := by
    by_contra! hh
    simp [ratio,show n = 0 by omega] at hn
    linarith
  rcases A_cases r n with hz|⟨_,G,hb,hf,hd⟩
  · simp [ratio,hz] at hn;linarith
  have ht : Regular (binary G) := by
    intro i x j k hij hik
    rw [binary_avg,binary_avg,hb i x j k hij hik]
  obtain ⟨X,c,hx,hrep,hpos,hc,h1,h2⟩ := boundaryPrice hr hn' ht
    (fun hg => hd ((binary_iff G).mp hg))
  refine ⟨n,hn',X,c,hx,hrep,fun i x j y => (hpos i x j y).1,?_,hc,h1,h2⟩
  intro i x j hij
  have he : ratio r n ≤ avg (binary G) i x j := by
    rw [binary_avg]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hf i x j hij) (by positivity)
  exact (hn.le.trans he).trans (div_le_div_of_nonneg_right
    (sum_le_sum (fun y _ => (hpos i x j y).2)) (by positivity))

end Formula
end
end
end Multipartite
