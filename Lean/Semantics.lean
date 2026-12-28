module
import SquareRoot
import Families
import WitnessSample
open Multipartite Filter
open scoped Topology
example : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r m : ℕ, R < r → 3 ≤ r → r ≤ m → 64 ≤ m →
    Real.sqrt m * (sInf {z : ℝ | Admissible r z} - sSup (values r m)) ≤ ε :=
  Signs.growing
example : ∀ m : ℕ, 64 ≤ m →
    Real.sqrt m * sSup {z : ℝ | ∃ r : ℕ,3 ≤ r ∧ z =
    sInf {c : ℝ | Admissible r c} - (A r m : ℝ)/m} ≤ 40960005 :=
  fun _ h => squareRootBound h
example (hs : Sample.Stratified) :
    Tendsto (fun m : ℕ => Real.sqrt (m:ℝ) * E m) atTop (nhds 0) := uniformOnly hs
example :
    ∃ c C : ℝ,0 < c ∧ 0 < C ∧ ∀ m : ℕ,64 ≤ m →
      c*Formula.rate m ≤ E m ∧ E m ≤ C*Formula.rate m ∧ |E m-Formula.rate m| ≤ C/m :=
  comparison
example (hs : Sample.Stratified) :
    (∃ c C : ℝ,0 < c ∧ 0 < C ∧ ∀ m : ℕ,64 ≤ m →
      c*Formula.rate m ≤ E m ∧ E m ≤ C*Formula.rate m ∧ |E m-Formula.rate m| ≤ C/m) ∧
    Tendsto (fun m : ℕ => Real.sqrt m * E m) atTop (nhds 0) ∧
    ∀ m : ℕ,64 ≤ m → 1/(m:ℝ) ≤ E m := lastStep hs

open Multipartite.Formula Matrix
example (r n : ℕ) (hr : 3 ≤ r) (hn : r ≤ n) (t : ℝ) :
    ∀ x : Mon r n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (G r n t) *ᵥ x :=
  strictG hr (by omega) t
example (r n : ℕ) (hn : 0 < n) :
    ∀ x : Mon r n → ℝ, 0 ≤ x ⬝ᵥ (H r n) *ᵥ x :=
  positiveH r hn

example (r n : ℕ) (hr : 3 ≤ r) (hn : r ≤ n) (t : ℝ) :
    0 < profile r n t ∧ profile r n t < 1 :=
  profileInterior hr (by omega) t

example (r n : ℕ) (hr : 3 ≤ r) (hn : r ≤ n) (z : Word r n → ℝ)
    (hz : ∀ a,0 ≤ z a) (hm : ∑ a,z a = 1) :
    let y := fun a => MvPolynomial.eval z (flatten a)
    (∀ a,0 ≤ y a) ∧ (∑ a,y a = 1) ∧ (∀ a,MvPolynomial.eval y (project a) = y a) := by
  obtain ⟨hp,hs⟩ := flattenSimplex hr (by omega : 0 < n) (z := z) ⟨hz,hm⟩
  exact ⟨hp,hs,congrFun (flatFixed hr z)⟩


example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ,64 ≤ m →
    let e := sSup {z : ℝ | ∃ r : ℕ,3 ≤ r ∧ z =
      sInf {u : ℝ | Admissible r u} - (A r m : ℝ)/m}
    let f := (1+(∑ r ∈ Finset.Icc 3 m,
      (∑ j ∈ Finset.range m,let t := ((j:ℝ)+1/2)/m; (profile r (m^2) t-profile r m t)^2)^m)^(1/(m:ℝ)))/m
    c*f ≤ e ∧ e ≤ C*f ∧ |e-f| ≤ C/m := comparison

example (m : ℕ) (hm : 64 ≤ m) : 1/(m:ℝ) ≤ E m :=
  errorLower (by omega)

example (h : Sample.Sampling.Families) :
    Tendsto (fun m : ℕ => Real.sqrt m * E m) atTop (nhds 0) :=
  (Sample.Sampling.mainOfFamilies h).2.1

example (r : ℕ) (hr : 3 ≤ r) :
    sInf {u : ℝ | Admissible r u} < 1 := Formula.strictThreshold hr

example (r : ℕ) (hr : 3 ≤ r) (p t : ℝ)
    (hp : 0 ≤ p) (hl : p < sInf {u : ℝ | Admissible r u})
    (ht : 0 ≤ t ∧ t ≤ 1) :
    ∃ n : ℕ,0 < n ∧ ∃ (T : Table r n) (Y : Sample.Price r n),
      (∀ i x j k,i ≠ j → i ≠ k → avg T i x j = avg T i x k) ∧
      (∀ i x j,i ≠ j → p-2*t ≤ avg T i x j) ∧
      (∀ a : Word r n,0 ≤ ∑ q : Formula.Pair r,Y q (a q.val.1) (a q.val.2)) ∧
      Sample.value Y T = -t/(1+t) ∧ Sample.value (fun q x y => |Y q x y|) T ≤ 1 :=
  Formula.negativeSample hr hp hl ht
