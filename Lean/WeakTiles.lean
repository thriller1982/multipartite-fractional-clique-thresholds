module
public import CutControl
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
end Formula
namespace Sample
namespace Sampling
open Formula Real

variable {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι]

def test (K : α → α → ℝ) (f g : α → ℝ) := E₂ fun x y => (f x*g y)*K x y

omit [Nonempty α] in
theorem testBound (K : α → α → ℝ) (f g : α → ℝ) {B d : ℝ} (hb : 0 ≤ B)
    (hf : ∀ x,0 ≤ f x ∧ f x ≤ B) (hg : ∀ x,0 ≤ g x ∧ g x ≤ B)
    (h : ∀ b c : α → Bool,test K (flag b) (flag c) ≤ d) :
    test K f g ≤ B*(B*d) := by
  have he (u v : α → ℝ) :
      test K u v = E₀ (fun x => u x*(E₀ fun y => v y*K x y)) := by
    simp only [test,E₂,mul_assoc,mulE]
  obtain ⟨b,hb'⟩ := replaceFlag f (fun x => E₀ fun y => g y*K x y) hf
  rw [← he,← he] at hb'
  have hv (v : α → ℝ) : test K (flag b) v = E₀ (fun y => v y*(E₀ fun x => flag b x*K x y)) := by
    unfold test E₂
    rw [commuteE]
    simp only [mul_comm (flag b _) (v _),mul_assoc,mulE]
  obtain ⟨c,hc⟩ := replaceFlag g (fun y => E₀ fun x => flag b x*K x y) hg
  rw [← hv,← hv] at hc
  exact hb'.trans (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left (h b c) hb)) hb)

def accurate (P : Cuts α) (f : ι → α → α → ℝ) (d : ℝ) :=
  ∀ i,∀ b c : α → Bool,test (fun x y => tile P (f i) x y-f i x y) (flag b) (flag c) ≤ d

omit [Fintype α] [Nonempty α] [Fintype ι] in
theorem weakTiles (ι : Type) [Fintype ι] {B d : ℝ} (hd : 0 < d) :
    ∃ k : ℕ,∀ (α : Type) [Fintype α] [Nonempty α] (f : ι → α → α → ℝ),
      (∀ i x y,|f i x y| ≤ B) → ∀ P : Cuts α,∃ Q : Cuts α,
        P ⊆ Q ∧ Q.card ≤ P.card+k ∧ accurate Q f d := by
  obtain ⟨k,hk⟩ := exists_nat_gt (Fintype.card ι*B^2/d^2)
  refine ⟨2*k,?_⟩
  intro α _ _ f hf P
  have hp := powerBounds hf P
  obtain ⟨Q,hq,hc,hs⟩ := stabilize (fun R => powerSum R f) (fun R => (powerBounds hf R).2)
    (show 0 < d^2 by positivity) k P (by linarith [(div_lt_iff₀ (by positivity : 0 < d^2)).mp hk])
  refine ⟨Q,hq,hc,fun i b c => rectMove _ _ _ _ hd fun R hr hr' => ?_⟩
  rw [← energyDiff hr]
  exact (variation hr f i).trans (hs R hr hr')

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
