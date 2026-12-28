module
import SquareRoot
import UniformLimit
import WitnessSample
import NegativeEdge
import BoundedPrices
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

open Formula in
example (r n : ℕ) (hr : 3 ≤ r) (hn : 0 < n) (X : Table r n) (Y : Costs r n)
    (hy : Sample.feasible (priceOf Y)) (p e : ℝ) (he : 0 < e) (he' : e < 1)
    (hL : (r:ℝ)*(1-p) ≤ 1-e) (hf : ∀ i a j,i ≠ j → p ≤ avg X i a j)
    (i a j b) (h : i ≠ j) :
    -2*edgeCost Y i a j b ≤
      ((r:ℝ)/n)*(2/e)*(loadRow X Y i a+loadRow X Y j b) +
      (r:ℝ)^2*(((r:ℝ)/n)^2*(2/e)*expense X Y) := by
  apply negativeEdge hr hn X Y _ he he' hL hf i a j b h
  intro x
  simpa [wordPrice,incidence,Fintype.sum_prod_type,mul_ite,ite_and,priceOf] using hy x

open Formula in
example (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ p : ℝ,p < sInf {u : ℝ | Admissible r u} →
      ∃ n : ℕ,0 < n ∧ ∃ (X : Table r n) (Y Z : Costs r n),
        Regular X ∧ Representable X ∧ (∀ i a j b,0 < X.val i a j b) ∧
        (∀ i a j,i ≠ j → p ≤ avg X i a j) ∧ Sample.feasible (priceOf Y) ∧
        (∀ b,|Y b| ≤ C) ∧ (∀ b,|Z b| ≤ entry X b) ∧
        (∀ i a j k (h : i ≠ j) (g : i ≠ k),
          ∑ b,Z (indexOfEdge i a j b h) = ∑ b,Z (indexOfEdge i a k b g)) ∧
        (∑ b,Y b*entry X b) = 0 ∧ (∑ b,Y b*Z b) = -(n:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := boundedPrices hr
  refine ⟨C,hC,fun p hp => ?_⟩
  obtain ⟨n,hn,A,hb⟩ := h p hp
  exact ⟨n,hn,A.X,A.Y,A.Z,A.regular,A.repr,A.pos,A.floor,validPrice A.valid,hb,
    A.bounded,balancedDirection A,A.contact,A.perturbs⟩

-- All conclusions of the main theorem, with no assumptions on the samples or rates.
open Formula in
example :
    let err := fun m : ℕ => sSup {z : ℝ | ∃ r : ℕ,3 ≤ r ∧ z =
      sInf {u : ℝ | Admissible r u} - (A r m : ℝ)/m}
    let rateAt := fun m : ℕ =>
      (1+(∑ r ∈ Finset.Icc 3 m,
        (∑ j ∈ Finset.range m,let t := ((j:ℝ)+1/2)/m; (profile r (m^2) t-profile r m t)^2)^m)^(1/(m:ℝ)))/m
    (∃ c C : ℝ,0 < c ∧ 0 < C ∧ ∀ m : ℕ,64 ≤ m →
      c*rateAt m ≤ err m ∧ err m ≤ C*rateAt m ∧ |err m-rateAt m| ≤ C/m ∧
      1/(m:ℝ) ≤ err m) ∧
    Tendsto (fun m : ℕ => Real.sqrt (m:ℝ)*err m) atTop (nhds 0) := by
  obtain ⟨⟨c,C,hc,hC,h⟩,ht,hl⟩ := mainResult
  exact ⟨⟨c,C,hc,hC,fun m hm => ⟨(h m hm).1,(h m hm).2.1,(h m hm).2.2,hl m hm⟩⟩,ht⟩
