module
public import RiskBound
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

theorem linkChoice (hn : 0 < n) (X : Table r n) (v : Costs r n) {p e L s : ℝ}
    (he : 0 < e) (he' : e < 1) (hl : 0 ≤ L) (hL : L*(1-p) ≤ 1-e)
    (hf : ∀ i a j,i ≠ j → p ≤ avg X i a j)
    (S : Finset (Fin r)) (B : Fin r → Finset (Fin n)) (w f g : Fin r → Fin n → ℝ)
    (hw : ∀ i a,0 ≤ w i a) (hu : ∀ i ∈ S,∀ a,w i a ≤ L/n)
    (hg : ∀ i a,0 ≤ g i a) (hm : ∀ i ∈ S,∑ a,w i a = s)
    (hb : ∀ i ∈ S,∑ a ∈ B i,w i a ≤ s-S.card) :
    ∃ x : Word r n,(∀ i ∈ S,x i ∉ B i) ∧
      (∑ i ∈ S,(f i (x i)+g i (x i))) + piece v S x ≤
      leftCost S s (fun i => prefixCost (w i) (f i)) + spent S w g +
        (S.card:ℝ)^2*((L/n)^2*(2/e)*expense X v) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hd := expenseNonneg X v
  obtain ⟨x,hx,hc⟩ := cheapWord S B (avoid X e) w f g (toll X v e)
    (show 0 ≤ (L/n)^2*(2/e)*expense X v by positivity) hw hg
    (fun i a j b => div_nonneg (riskPos X v i a j b) he.le) (tollDiagonal X v e)
    hm hb (fun i _ j hj hij a => avoidMass he' hl hL hn i a j (hf i a j hij) _ (hu j hj))
    (fun i _ j _ _ a b => avoidSwap X e i a j b)
    (fun i hi j hj _ => tollBound X v he hl w hw i j (hu i hi) (hu j hj))
  refine ⟨x,fun i hi => (hx i hi).1,le_trans ?_ hc⟩
  unfold jointCost piece
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  by_cases hij : i = j
  · subst j;rw [tollDiagonal];simp [edgeCost]
  exact tollCovers _ _ he _ _ _ _ ((hx i hi).2 j hj hij)

end Formula
end
end
end Multipartite
