module
import SquareRoot
import MomentBound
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
example (hc : Formula.MaxMoment) :
    ∃ c C : ℝ,0 < c ∧ 0 < C ∧ ∀ m : ℕ,64 ≤ m →
      c*Formula.rate m ≤ E m ∧ E m ≤ C*Formula.rate m ∧ |E m-Formula.rate m| ≤ C/m :=
  compareOnly (Formula.comparisonsOfRatios (Formula.ratiosOfMax hc))
example (hs : Sample.Stratified) (hc : Formula.MaxMoment) :
    (∃ c C : ℝ,0 < c ∧ 0 < C ∧ ∀ m : ℕ,64 ≤ m →
      c*Formula.rate m ≤ E m ∧ E m ≤ C*Formula.rate m ∧ |E m-Formula.rate m| ≤ C/m) ∧
    Tendsto (fun m : ℕ => Real.sqrt m * E m) atTop (nhds 0) ∧
    ∀ m : ℕ,64 ≤ m → 1/(m:ℝ) ≤ E m := Signs.twoRemaining hs (Formula.comparisonsOfRatios (Formula.ratiosOfMax hc))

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
