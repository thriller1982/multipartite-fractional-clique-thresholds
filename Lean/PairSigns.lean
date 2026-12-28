module
public import Choice
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Signs
open Real Transfer

def label (i : Fin 2) (x : Fin n) : Fin (2*n) := finProdFinEquiv (i,x)
def toggle (s : Fin n → Bool) (p : Fin 2 × Fin n) :=
  ((if s p.2 then Equiv.refl (Fin 2) else Equiv.swap 0 1) p.1,p.2)

def flipPair (s : Fin n → Bool) : Fin 2 × Fin n ≃ Fin 2 × Fin n :=
  (show Function.Involutive (toggle s) by
    rintro ⟨i,x⟩
    cases h : s x <;> simp [toggle,h]).toPerm

def splitBy (s : Fin n → Bool) : Fin (2*n) ≃ Fin 2 × Fin n :=
  finProdFinEquiv.symm.trans (flipPair s)

def diffRow (f : Fin (2*n) → ℝ) (x : Fin n) := f (label 0 x) - f (label 1 x)

theorem pairTotal (f : Fin (2*n) → ℝ) :
    ∑ x,f x = ∑ x : Fin n,(f (label 0 x)+f (label 1 x)) := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin n ≃ _),Fintype.sum_prod_type,
    Fin.sum_univ_two,sum_add_distrib]
  rfl

theorem splitError (hn : 0 < n) (f : Fin (2*n) → ℝ) (s : Fin n → Bool) (i : Fin 2) :
    |Sample.mean (fun x => f ((splitBy s).symm (i,x))) - Sample.mean f| =
      |total (diffRow f) s| / (2*n : ℝ) := by
  let c := if i = 0 then (1:ℝ) else -1
  have he (x : Fin n) :
      2*f ((splitBy s).symm (i,x))-(f (label 0 x)+f (label 1 x)) =
      c*(diffRow f x*bit (s x)) := by
    change 2*f (finProdFinEquiv (toggle s (i,x))) - _ = _
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl <;> cases h : s x <;>
      simp [c,diffRow,bit,toggle,label,h] <;> ring
  have hh := sum_congr (s₁ := univ) rfl (fun x _ => he x)
  rw [sum_sub_distrib,← mul_sum,← pairTotal,← mul_sum] at hh
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold Sample.mean total
  push_cast
  rw [show (∑ x,f ((splitBy s).symm (i,x)))/(n:ℝ)-(∑ x,f x)/(2*n:ℝ) =
      (2*(∑ x,f ((splitBy s).symm (i,x)))-∑ x,f x)/(2*n:ℝ) by field_simp,
      hh,abs_div,abs_mul,show |c|=1 by unfold c;split <;> norm_num,
      abs_of_pos (by positivity : (0:ℝ)<2*n),one_mul]

theorem diffBound (f : Fin (2*n) → ℝ) (hf : ∀ x,0 ≤ f x ∧ f x ≤ 1) :
    (∀ x,|diffRow f x| ≤ 1) ∧ ∑ x,(diffRow f x)^2 ≤ ∑ x,(1-f x) := by
  constructor
  · intro x
    unfold diffRow
    exact abs_le.mpr ⟨by linarith [hf (label 0 x),hf (label 1 x)],
      by linarith [hf (label 0 x),hf (label 1 x)]⟩
  · rw [pairTotal]
    apply sum_le_sum
    intro x _
    have h := hf (label 0 x)
    have g := hf (label 1 x)
    unfold diffRow
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr g.2)]

end Signs
end
end
end Multipartite
