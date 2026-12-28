module
public import Tail
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
open MvPolynomial

abbrev Pair (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}
abbrev Single (r n : ℕ) := Fin r × Fin n
abbrev Double (r n : ℕ) := Pair r × Fin n × Fin n
abbrev Label (r n : ℕ) := Option (Single r n) × Double r n
def N (r n : ℕ) := n^r
def D (r n : ℕ) := r.choose 2 * n^2
def R (r n : ℕ) := (1+r*n)*D r n
def k (r n : ℕ) := (N r n)^6

abbrev J (r n : ℕ) :=
  {t : Word r n // (univ.filter (fun i => (t i).val ≠ 0)).card ≤ 2}
abbrev Mon (r n : ℕ) :=
  {a : J r n → Fin (k r n + 1) // (∑ x, (a x).val) = k r n}

abbrev Poly (ι : Type) := MvPolynomial ι ℝ
def average (I : Finset (Fin r)) (a : Word r n) : Poly (Word r n) :=
  let S := univ.filter fun t : Word r n => ∀ i ∈ I, t i = a i
  C (S.card : ℝ)⁻¹ * ∑ t ∈ S, X t

def project (a : Word r n) : Poly (Word r n) :=
  (∑ p : Pair r, average {p.val.1,p.val.2} a) -
    C ((r-2 : ℕ) : ℝ)*(∑ i,average {i} a) +
    C (((r-1).choose 2 : ℕ) : ℝ)*average ∅ a

def flatten (a : Word r n) : Poly (Word r n) :=
  let u : Poly (Word r n) := C (N r n : ℝ)⁻¹
  let sq : Poly (Word r n) := ∑ t : Word r n,(X t-project t)^2
  u+(1-u^2)*(1-sq)^((N r n)^4)*(project a-u)

def point (t : ℝ) (l : Label r n) (a : Word r n) : ℝ :=
  let p := l.2.1.val
  let b : ℝ := if a p.1 = l.2.2.1 ∧ a p.2 = l.2.2.2 then 1/(n:ℝ)^(r-2) else 0
  match l.1 with
  | none => b
  | some (i,x) => ((if a i = x then 1/(n:ℝ)^(r-1) else 0)-t*b)/(1-t)

def affine (t : ℝ) (a : Word r n) : Poly (Label r n) :=
  ∑ l : Label r n,X l * C (point t l a)

def mon {ι : Type} (F : Word r n → Poly ι) (a : Mon r n) :=
  ∏ x : J r n,(F x.val)^(a.val x).val

def oddProduct (e : ℕ) : ℝ := ∏ j ∈ range e, (2*(j:ℝ)+1)

def moment {ι : Type} (b : ℕ) (P : Poly ι) : ℝ :=
  ∑ a ∈ P.support, P.coeff a *
    (∏ i ∈ a.support,oddProduct (a i)) /
    (∏ j ∈ range (a.sum fun _ e => e),((b:ℝ)+2*j))

def H (r n : ℕ) : Matrix (Mon r n) (Mon r n) ℝ :=
  fun a c => moment (N r n) (mon flatten a * mon flatten c)

def G (r n : ℕ) (t : ℝ) : Matrix (Mon r n) (Mon r n) ℝ :=
  fun a c => moment (R r n) (mon (affine t) a * mon (affine t) c)

def profile (r n : ℕ) (t : ℝ) : ℝ :=
  let T := Matrix.trace ((G r n t)⁻¹ * H r n)
  let Q := (2*k r n+R r n).choose (R r n)
  T/((Q:ℝ)^3+T)

def score (r m : ℕ) : ℝ :=
  ∑ j ∈ range m, let t := ((j:ℝ)+1/2)/m
                 (profile r (m^2) t-profile r m t)^2

def rate (m : ℕ) : ℝ :=
  (1+(∑ r ∈ Icc 3 m,(score r m)^m)^(1/(m:ℝ)))/m

theorem score_nonneg (r m : ℕ) : 0 ≤ score r m :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem rate_lower (m : ℕ) : 1/(m:ℝ) ≤ rate m := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_right (Real.rpow_nonneg (sum_nonneg fun r _ =>
    pow_nonneg (score_nonneg r m) m) _)

theorem gramSymm {ι : Type} (F : Word r n → Poly ι) (b : ℕ) (a c : Mon r n) :
    moment b (mon F a * mon F c) = moment b (mon F c * mon F a) := by rw [mul_comm]

end Formula

def UniformRate : Prop := Tendsto (fun m : ℕ => Real.sqrt (m:ℝ)*E m) atTop (nhds 0)

def Comparison : Prop := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ,64 ≤ m →
  c*Formula.rate m ≤ E m ∧ E m ≤ C*Formula.rate m ∧ |E m-Formula.rate m| ≤ C/m

def MainResult : Prop := Comparison ∧ UniformRate ∧ ∀ m : ℕ,64 ≤ m → 1/(m:ℝ) ≤ E m

#print axioms Formula.rate_lower
end
end
end Multipartite
