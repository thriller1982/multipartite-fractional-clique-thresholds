module
public import FiniteHull
public import TargetsJ
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

theorem coneDual {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (x : κ → ℝ) {p : ℝ} (hp : 0 < p)
    (hv : ∀ i,∑ j,v i j = p) (hx : ∀ j,0 ≤ x j)
    (h : ¬ ∃ w : ι → ℝ, (∀ i,0 ≤ w i) ∧ ∀ j, (∑ i,w i * v i j) = x j) :
    ∃ c : κ → ℝ, (∀ i,0 < ∑ j,c j * v i j) ∧ ∑ j,c j*x j < 0 := by
  have he : ∃ j,0 < x j := by
    by_contra! hh
    exact h ⟨0,fun _ => le_rfl,fun j => by simp [le_antisymm (hh j) (hx j)]⟩
  let s := ∑ j,x j
  have hs : 0 < s := sum_pos' (fun i _ => hx i) (by simpa using he)
  by_contra! hn
  apply h
  have hg (i) : (∑ j,p⁻¹*v i j) = 1 := by rw [← mul_sum,hv,inv_mul_cancel₀ hp.ne']
  have hm : (∑ j,s⁻¹*x j) = 1 := by rw [← mul_sum];exact inv_mul_cancel₀ hs.ne'
  obtain ⟨w,hw,heq⟩ := hullDual (fun i j => p⁻¹*v i j) (fun j => s⁻¹*x j) hg hm (by
    intro c hc
    have hd (a : ℝ) (y : κ → ℝ) : ∑ j,c j * (a*y j) = a*∑ j,c j*y j := by
      simp only [mul_sum,mul_left_comm]
    rw [hd]
    refine mul_nonneg (by positivity) (hn c ?_)
    intro i
    have hi := hc i
    rw [hd] at hi
    exact pos_of_mul_pos_right hi (by positivity))
  refine ⟨fun i => s*(w i*p⁻¹),fun i => mul_nonneg hs.le (mul_nonneg (hw.1 i) (by positivity)),?_⟩
  intro j
  simp only [mul_assoc,← mul_sum,heq,mul_inv_cancel_left₀ hs.ne']

def incidence (a : Word r n) (b : Double r n) : ℝ :=
  if a b.1.val.1 = b.2.1 ∧ a b.1.val.2 = b.2.2 then 1 else 0

def entry (T : Table r n) (b : Double r n) := T.val b.1.val.1 b.2.1 b.1.val.2 b.2.2

theorem incidenceSum (a : Word r n) : ∑ b,incidence a b = (r.choose 2:ℝ) := by
  simp [incidence,Fintype.sum_prod_type,ite_and,cardPair]

theorem wordSeparation (hr : 3 ≤ r) {T : Table r n} (ht : ¬ Representable T) :
    ∃ c : Double r n → ℝ, (∀ a,0 < ∑ b,c b * incidence a b) ∧ ∑ b,c b * entry T b < 0 := by
  apply coneDual incidence (entry T) (p := r.choose 2)
    (by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ r)) incidenceSum
    (fun b => (T.bounds _ _ _ _).1)
  rintro ⟨w,hw,he⟩
  apply ht
  refine ⟨w,hw,fun i x j y hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hl|hl
  · simpa [incidence,entry,mul_ite] using he (⟨(i,j),hl⟩,x,y)
  · rw [T.symm]
    simpa [incidence,entry,mul_ite,and_comm] using he (⟨(j,i),hl⟩,y,x)

end Formula
end
end
end Multipartite
