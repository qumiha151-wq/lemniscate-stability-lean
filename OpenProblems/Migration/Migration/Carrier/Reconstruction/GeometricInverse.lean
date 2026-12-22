import Migration.Carrier.Reconstruction.AdmissibleTests

/-! # Periodic right inversion for the original normal defect -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Reconstruction

section

open Frequency Evolution LongPeriod CellFourier
variable {N : ℤ} {a b t : ℝ} {j k r : ℕ} {p q : ℤ → Paths a b}
  (l : a ≤ b) (x : ℝ)

open Modulation PhaseLinear
variable {Y : ℝ → ℝ → ℂ} {A B δ η C L J K : ℝ}

structure Background (Y : ℝ → ℝ → ℂ) (A B : ℝ) where
  δ : ℝ
  lt : A < B
  control : Control Y (Icc A B) δ
  cycle : Modulation.Cyclic Y
  follows : Follows Y (Icc A B)
  H : Tangent
  fits : H.Fits Y A B
  d : ℝ
  rate : Rate H.c A B d
  R : Remainders
  bounds : R.Controlled (Icc A B) δ
  formula : Fourth.Exact Y (Icc A B) δ R

theorem prepare {ε : ℝ} (s : 0 < ε) (l : A < B)
    (h : RegularOn Y (Icc (A-ε) (B+ε))) (p : Modulation.Cyclic Y) (f : Follows Y (Icc A B)) :
    Nonempty (Background Y A B) := by
  have q : Icc A B ⊆ Icc (A-ε) (B+ε) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have u : RegularOn Y (Icc A B) :=
    ⟨fun t ht => h.smooth t (q ht),fun t ht => h.regular t (q ht)⟩
  obtain ⟨δ,b⟩ := u.control isCompact_Icc
  obtain ⟨H,v⟩ := regular_tangent s l.le h p
  obtain ⟨d,w⟩ := H.rate A B
  obtain ⟨R,r,a⟩ := Fourth.coefficients b p isCompact_Icc
  exact ⟨⟨δ,l,b,p,f,H,v,d,w,R,r,a⟩⟩

structure Solver (D : Background Y A B) (N : ℤ) (a b : ℝ) (j : ℕ) (C L J : ℝ) where
  positive : 0 < N
  small : (N:ℝ)⁻¹ ∈ Icc (-D.δ) D.δ
  clock : Dilation A B a b (TwoModes.rate N)
  η : ℝ
  pos : 0 < η
  half : η ≤ 1/2
  M : Column → ℝ
  right : Answer clock D.rate D.R j M η C L J

theorem Background.solvers (D : Background Y A B) (j : ℕ) :
    ∃ C L J K : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ J ∧ 0 ≤ K ∧
    ∀ᶠ N : ℤ in atTop, 0 < N ∧ ∀ {a b}, Dilation A B a b (TwoModes.rate N) →
      Nonempty (Solver D N a b j C L J) ∧
      ∃ z : ℤ → Paths a b, Expansion N j z (errorField Y (N:ℝ)⁻¹) (K * (N:ℝ)⁻¹^2) := by
  obtain ⟨M,η,C,L,J,_,v,u,b₁,b₂,b₃,r⟩ :=
    column_inverse D.rate D.lt D.control.pos D.bounds j
  obtain ⟨K,k,z⟩ := defect_series D.control D.cycle D.follows j
  refine ⟨C,L,J,K,b₁,b₂,b₃,k,?_⟩
  filter_upwards [r] with N h
  refine ⟨h.1,?_⟩
  intro a b g
  obtain ⟨T⟩ := h.2.2 g
  exact ⟨⟨⟨h.1,h.2.1,g,η,v,u,M,T⟩⟩,z h.1 h.2.1 g.clock⟩

end

/-! ## Right inversion of the directional derivative of the original normalized normal defect -/

section

open Frequency Evolution LongPeriod CellFourier
variable {N : ℤ} {a b t : ℝ} {j k r : ℕ} {p q : ℤ → Paths a b}
  (l : a ≤ b) (x : ℝ)

open Modulation PhaseLinear
variable {Y : ℝ → ℝ → ℂ} {A B δ η C L J K : ℝ}

namespace Solver
variable {D : Background Y A B} (S : Solver D N a b j C L J)
  (s : OrderSum (LongPeriod.weight N) j p)

def apply := response S.right s

def direction := (S.apply s).displacement Y

include S in
theorem range (v : t ∈ Icc a b) : slowTime (N:ℝ)⁻¹ t ∈ Icc A B :=
  S.clock.clock.range _ v

theorem regular (v : t ∈ Ioo a b) : ContDiff ℝ 4 (S.direction s t) ∧
    DifferentiableAt ℝ (fun y => S.direction s y x) t :=
  (S.apply s).regularity x D.control.base (S.range (Ioo_subset_Icc_self v)) v

theorem fields_inverse (v : t ∈ Ioo a b) :
    original Y (point N t x) (fields (S.direction s) t x) =
      (signal N S.clock.le p t x).re := by
  let W := S.apply s
  exact (D.formula _ S.small t (S.range (Ioo_subset_Icc_self v)) x W.U W.V (W.w t x)
    (W.six t) (W.pair x v) (W.V_time x v)).trans
    (interior_equation x S.right s S.positive S.pos S.half D.fits v)

theorem right_inverse (v : t ∈ Ioo a b) :
    let e := (N:ℝ)⁻¹
    HasDerivAt (fun r₀ => normalized Y (perturb (track Y e) (S.direction s) r₀) e t x)
      (signal N S.clock.le p t x).re 0 := by
  have h := S.regular x s v
  have u : (N:ℝ)⁻¹ ≠ 0 := inv_ne_zero (Int.cast_ne_zero.mpr S.positive.ne')
  exact (Fourth.normalized_d D.control D.cycle D.follows S.small u
    (S.range (Ioo_subset_Icc_self v)) (H:=S.direction s) h.1 h.2).congr_deriv
      (S.fields_inverse x s v)

theorem cancel (z : Expansion N j p (errorField Y (N:ℝ)⁻¹) K) (v : t ∈ Ioo a b) :
    let e := (N:ℝ)⁻¹
    HasDerivAt (fun r₀ => normalized Y (perturb (track Y e) (S.direction z.sum) (-r₀)) e t x)
      (-normalized Y (track Y e) e t x) 0 := by
  let τ : Icc a b := ⟨t,Ioo_subset_Icc_self v⟩
  have j₀ : (signal N S.clock.le p t x).re =
      normalized Y (track Y (N:ℝ)⁻¹) (N:ℝ)⁻¹ t x :=
    congrArg Complex.re ((signal_eq S.clock.le N p τ x).trans (z.value.eval τ x))
  have f := S.right_inverse x z.sum v
  rw [j₀] at f
  rw [← neg_zero] at f
  simpa [Function.comp_def] using f.comp 0 (hasDerivAt_id' (0:ℝ)).neg
end Solver

end

end Reconstruction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Reconstruction.prepare
#print axioms MigrationGeometry.Carrier.Reconstruction.Background.solvers
#print axioms MigrationGeometry.Carrier.Reconstruction.Solver.fields_inverse
#print axioms MigrationGeometry.Carrier.Reconstruction.Solver.right_inverse
#print axioms MigrationGeometry.Carrier.Reconstruction.Solver.cancel
