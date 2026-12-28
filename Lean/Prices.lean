module
public import Marginal
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open Transfer

theorem equalProj (hr : 3 ≤ r) {c w : Word r n → ℝ}
    (he : ∀ i x j y,i ≠ j → pair c i x j y = pair w i x j y) : proj c = proj w := by
  have ha (p : Pair r) : av (positions p) c = av (positions p) w := by
    funext a
    rw [avEq,avEq]
    congr 1
    have h := he p.val.1 (a p.val.1) p.val.2 (a p.val.2) p.property.ne
    simpa [block,positions,pair,sum_filter] using h
  have hb (I : Finset (Fin r)) (hi : I.card ≤ 2) : av I c = av I w := by
    obtain ⟨s,hsub,_,hc⟩ := exists_subsuperset_card_eq (subset_univ I) hi (by simp;omega)
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
    obtain ⟨q,hq⟩ : ∃ q : Pair r,I ⊆ positions q := by
      rcases lt_or_gt_of_ne hij with h|h
      · exact ⟨⟨(i,j),h⟩,hsub⟩
      · rw [pair_comm] at hsub
        exact ⟨⟨(j,i),h⟩,hsub⟩
    have hh (z : Word r n → ℝ) : ∑ a,av I c a*z a = ∑ a,av I w a*z a := by
      have hf : av (positions q) (av I z) = av I z :=
        avFix _ _ (supportedMono (avSupported I z) hq)
      rw [avSymm,avSymm I w,← hf,← avSymm,← avSymm _ w,ha]
    funext a
    simpa [Pi.single_apply] using hh (Pi.single a 1)
  funext a
  simp only [projEq,show ∀ p : Pair r,av {p.val.1,p.val.2} c = av {p.val.1,p.val.2} w from ha,
    show ∀ i,av {i} c = av {i} w from fun i => hb _ (by simp),hb ∅ (by simp)]

theorem witnessPrice (hr : 3 ≤ r) {h c : Word r n → ℝ}
    (hz : Urn.simplex h) (hf : proj h = h) {T : Table r n} {b : ℝ}
    (hb : 0 < b) (he : ∀ i x j y,i ≠ j → pair c i x j y = b*T.val i x j y)
    (ht : Representable T) : 0 ≤ ∑ a,c a*h a := by
  obtain ⟨w,hw,hw'⟩ := ht
  have hp : proj c = proj (fun a => b*w a) := by
    apply equalProj hr
    intro i x j y hij
    rw [he i x j y hij,←hw' i x j y hij]
    simp [pair,mul_sum,mul_ite]
  conv_rhs => rw [← hf]
  rw [← projSymm,hp,projSymm,hf]
  exact sum_nonneg fun a _ => mul_nonneg (mul_nonneg hb.le (hw a)) (hz.1 a)

theorem normalized (hr : 3 ≤ r) (hn : 0 < n) (c : Word r n → ℝ) {t : ℝ} (ht : t < 1)
    (h : ∀ l : Label r n,0 < ∑ a,c a*point t l a) :
    ∃ (T : Table r n) (b : ℝ),0 < b ∧ Regular T ∧
      (∀ i x j,i ≠ j → t < avg T i x j) ∧
      (∀ i x j y,i ≠ j → pair c i x j y = b*T.val i x j y) := by
  have hpos (d : Double r n) : 0 < price c d := by rw [← pointNone t];exact h _
  obtain ⟨l⟩ := labelExists hr hn
  obtain ⟨p,_,hm⟩ := exists_max_image univ (price c) ⟨l.2,mem_univ _⟩
  let M := price c p
  have hp : 0 < M := hpos p
  have he (i x j y) (hij : i ≠ j) : 0 ≤ twoCost c i x j y ∧ twoCost c i x j y ≤ M := by
    rcases lt_or_gt_of_ne hij with h1|h1
    · let d : Double r n := (⟨(i,j),h1⟩,x,y)
      exact ⟨(hpos d).le,hm d (mem_univ d)⟩
    · rw [twoSymm]
      let d : Double r n := (⟨(j,i),h1⟩,y,x)
      exact ⟨(hpos d).le,hm d (mem_univ d)⟩
  let T : Table r n := {
    val := fun i x j y => if i = j then 0 else twoCost c i x j y / M
    symm := by intro i x j y;rw [twoSymm];simp only [eq_comm (a := i)]
    bounds := by
      intro i x j y
      split
      · simp
      next hij =>
        exact ⟨div_nonneg (he i x j y hij).1 hp.le,(div_le_one hp).mpr (he i x j y hij).2⟩ }
  have heq (i x j) (hij : i ≠ j) : avg T i x j = oneCost c i x / M := by
    rw [← twoAvg hr c i x j]
    simp only [avg,T,ite_eq_right hij,div_eq_mul_inv,← sum_mul]
    ring
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨T,(n:ℝ)^(r-2)*M,by positivity,fun i x j k hij hik =>
    (heq i x j hij).trans (heq i x k hik).symm,?_,?_⟩
  · intro i x j hij
    rw [heq i x j hij,lt_div_iff₀ hp]
    have h1 := h (some (i,x),p)
    rw [pointSome] at h1
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp h1)
  intro i x j y hij
  simp only [T,ite_eq_right hij,twoCost]
  field_simp

end Formula
end
end
end Multipartite
