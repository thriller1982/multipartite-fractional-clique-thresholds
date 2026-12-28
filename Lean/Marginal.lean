module
public import PairProjection
public import Closest
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open Transfer

theorem pairConst (hr : 3 ≤ r) (hn : 0 < n) (i : Fin r) (x : Fin n) (j : Fin r)
    (y : Fin n) (hij : i ≠ j) :
    pair (fun _ => 1) i x j y = (n:ℝ)^(r-2) := by
  have he (u v : Fin n) : pair (fun _ => 1) i u j v = pair (fun _ => 1) i x j y := by
    let e : Word r n ≃ Word r n := Equiv.piCongrRight fun k : Fin r =>
      if k = i then Equiv.swap u x else Equiv.swap v y
    unfold pair
    refine Fintype.sum_equiv e _ _ fun a => ?_
    simp [e,Equiv.piCongrRight,hij.symm,← Equiv.eq_symm_apply]
  have h : (∑ u : Fin n,∑ v,pair (fun _ => 1) i u j v) = (n:ℝ)^r := by
    simp_rw [pairSum]
    rw [sum_comm]
    simp
  have h' : (∑ u : Fin n,∑ v,pair (fun _ => 1) i u j v) =
      (n:ℝ)^2 * pair (fun _ => 1) i x j y := by
    rw [sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => he u v))]
    simp [sq,mul_assoc]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  rw [← h',h,← pow_add,show 2+(r-2)=r by omega]

theorem singleConst (hr : 3 ≤ r) (hn : 0 < n) (i : Fin r) (x : Fin n) :
    (∑ a : Word r n,if a i = x then (1:ℝ) else 0) = (n:ℝ)^(r-1) := by
  obtain ⟨j,hij⟩ : ∃ j : Fin r,i ≠ j := by
    let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨j,hj.symm⟩
  rw [← pairSum _ i x j]
  simp_rw [fun y => pairConst hr hn i x j y hij]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← pow_succ',show r-2+1=r-1 by omega]

def oneCost (c : Word r n → ℝ) (i : Fin r) (x : Fin n) :=
  (∑ a,if a i = x then c a else 0)/(n:ℝ)^(r-1)

def twoCost (c : Word r n → ℝ) (i : Fin r) (x : Fin n) (j : Fin r) (y : Fin n) :=
  pair c i x j y / (n:ℝ)^(r-2)

theorem twoSymm (c : Word r n → ℝ) (i x j y) : twoCost c i x j y = twoCost c j y i x := by
  simp [twoCost,pair,and_comm]

theorem twoAvg (hr : 3 ≤ r) (c : Word r n → ℝ) (i x j) :
    (∑ y,twoCost c i x j y)/(n:ℝ) = oneCost c i x := by
  unfold twoCost oneCost
  simp only [div_eq_mul_inv,← sum_mul,pairSum]
  rw [mul_assoc,← mul_inv,← pow_succ,show r-2+1=r-1 by omega]

def price (c : Word r n → ℝ) (b : Double r n) :=
  twoCost c b.1.val.1 b.2.1 b.1.val.2 b.2.2

theorem pointNone (t : ℝ) (c : Word r n → ℝ) (b : Double r n) :
    ∑ a,c a * point t (none,b) a = price c b := by
  simp [point,price,twoCost,pair,mul_ite,div_eq_mul_inv]
  simp [sum_mul,ite_mul]

theorem pointSome (t : ℝ) (c : Word r n → ℝ) (b : Double r n) (i : Fin r) (x : Fin n) :
    ∑ a,c a * point t (some (i,x),b) a = (oneCost c i x - t * price c b)/(1-t) := by
  rw [← pointNone t]
  simp only [point,oneCost,div_eq_mul_inv]
  simp only [← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib]
  congr 1
  simp [mul_ite,mul_sum,mul_comm,mul_assoc]

theorem pointMass (hr : 3 ≤ r) (hn : 0 < n) {t : ℝ} (ht : t < 1) (l : Label r n) :
    ∑ a,point t l a = 1 := by
  let c : Word r n → ℝ := fun _ => 1
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he (b : Double r n) : price c b = 1 := by
    unfold price twoCost c
    rw [pairConst hr hn _ _ _ _ b.1.property.ne,div_self (by positivity)]
  rcases l with ⟨_|⟨i,x⟩,b⟩
  · simpa [c] using (pointNone t c b).trans (he b)
  · have hx : oneCost c i x = 1 := by
      unfold oneCost c
      rw [singleConst hr hn,div_self (by positivity)]
    have h := pointSome t c b i x
    rw [hx,he,mul_one,div_self (by linarith)] at h
    simpa [c] using h

end Formula
end
end
end Multipartite
