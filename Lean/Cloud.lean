module
public import DrawMean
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

variable {C p : ℝ}

structure Cloud (r m n : ℕ) (C p : ℝ) where
  X : Fin r → Fin m → Fin n → Fin r → Fin m → Fin n → ℝ
  Y : Pair r → Fin m → Fin n → Fin m → Fin n → ℝ
  d : Fin r → Fin m → Fin n → ℝ
  bounds : ∀ i x a j y b,0 ≤ X i x a j y b ∧ X i x a j y b ≤ 1
  symm : ∀ i x a j y b,X i x a j y b = X j y b i x a
  rows : ∀ i x a j,i ≠ j → E₀ (fun y => E₀ (X i x a j y)) = d i x a
  floor : ∀ i x a,p ≤ d i x a
  bounded : ∀ q x a y b,|Y q x a y b| ≤ C
  valid : ∀ (v : Word r m) (u : Word r n),
    0 ≤ ∑ q : Pair r,Y q (v q.val.1) (u q.val.1) (v q.val.2) (u q.val.2)

namespace Cloud
variable (A : Cloud r m n C p)

def table (s : Trial r m n) : Table r m where
  val i x j y := A.X i x (s (i,x)) j y (s (j,y))
  bounds i x j y := A.bounds i x _ j y _
  symm i x j y := A.symm i x _ j y _

def price (s : Trial r m n) : Price r m := fun q x y =>
  A.Y q x (s (q.val.1,x)) y (s (q.val.2,y))

def pairing := ∑ q : Pair r,E₀ fun x : Fin m => E₀ fun y : Fin m =>
  E₀ fun a => E₀ fun b => A.Y q x a y b * A.X q.val.1 x a q.val.2 y b

def deviation (s : Trial r m n) (i : Fin r) (x : Fin m) (j : Fin r) :=
  if i = j then 0 else A.d i x (s (i,x))-avg (A.table s) i x j

def residual (i : Fin r) (x : Fin m) (j : Fin r) (y : Fin m) (a b : Fin n) :=
  E₀ (A.X i x a j y)-A.X i x a j y b

def energy (i j : Fin r) := E₀ fun x => E₀ fun y => E₀ fun a =>
  E₀ fun b => A.residual i x j y a b ^ 2

theorem sameMean (f : Fin m → ℝ) : mean f = E₀ f := by simp [mean,E₀]

theorem expectedValue [NeZero n] :
    E₀ (fun s => value (A.price s) (A.table s)) = A.pairing := by
  simp only [value,pairing,sameMean,table,price]
  rw [sumE]
  refine sum_congr rfl fun q _ => ?_
  rw [commuteE]
  refine congrArg E₀ (funext fun x => ?_)
  rw [commuteE]
  refine congrArg E₀ (funext fun y => ?_)
  exact pairE (show (q.val.1,x) ≠ (q.val.2,y) by simp [q.property.ne])
    (fun a b => A.Y q x a y b * A.X q.val.1 x a q.val.2 y b)

theorem centered [NeZero n] (i x j y a) : E₀ (A.residual i x j y a) = 0 := by
  have hh (f : Fin n → ℝ) : E₀ (fun b => E₀ f - f b) = 0 := by
    simp only [sub_eq_add_neg,← neg_one_mul (f _),addE,constE,mulE]
    ring
  exact hh _

theorem expectedSq [NeZero n] {i j : Fin r} (hij : i ≠ j) :
    E₀ (fun x => E₀ (fun s => (A.deviation s i x j)^2)) = (m:ℝ)⁻¹*A.energy i j := by
  unfold energy
  rw [← mulE]
  refine congrArg E₀ (funext fun x => ?_)
  have he (s : Trial r m n) : A.deviation s i x j =
      E₀ (fun y => A.residual i x j y (s (i,x)) (s (j,y))) := by
    rw [deviation,ite_eq_right hij,← A.rows _ _ _ _ hij]
    simp only [residual,avg,table,E₀,Fintype.card_fin,sum_sub_distrib,sub_div]
  simp_rw [he]
  exact variance hij x (A.residual i x j) (A.centered i x j)

end Cloud

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
