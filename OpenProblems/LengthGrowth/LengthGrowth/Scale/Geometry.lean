import LengthGrowth.Scale.Tests

/-! Stress, bending moment and closure in a real inner product space. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev Op (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

def biv : V →L[ℝ] V →L[ℝ] Op V :=
  let r : V →L[ℝ] V →L[ℝ] Op V := InnerProductSpace.rankOne ℝ
  r - r.flip

theorem biv_apply (u v z : V) : biv u v z = ⟪v,z⟫ • u - ⟪u,z⟫ • v := by
  change (InnerProductSpace.rankOne ℝ u v z) - (InnerProductSpace.rankOne ℝ v u z) = _
  rw [InnerProductSpace.rankOne_apply,InnerProductSpace.rankOne_apply]

theorem biv_norm (u v : V) : ‖biv u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  change ‖InnerProductSpace.rankOne ℝ u v - InnerProductSpace.rankOne ℝ v u‖ ≤ _
  apply (norm_sub_le ..).trans
  rw [InnerProductSpace.norm_rankOne,InnerProductSpace.norm_rankOne]
  exact le_of_eq (by ring)

theorem biv_swap (u v : V) : biv u v = -biv v u := by
  ext z
  rw [neg_apply,biv_apply,biv_apply,neg_sub]

@[simp] theorem biv_self (u : V) : biv u u = 0 := by
  ext z
  rw [biv_apply,sub_self,zero_apply]

theorem biv_smul (r : ℝ) (u v : V) : biv (r • u) v = r • biv u v := by
  rw [map_smul,smul_apply]

def Anti (U : Op V) : Prop := ∀ x y, ⟪U x,y⟫ = -⟪U y,x⟫

theorem biv_anti (u v : V) : Anti (biv u v) := by
  intro x y
  rw [biv_apply,biv_apply,inner_sub_left,inner_sub_left]
  simp only [real_inner_smul_left]
  ring

theorem Anti.null {U : Op V} (u : Anti U) (x : V) : ⟪U x,x⟫ = 0 := by
  linarith only [u x x]

theorem d_biv {f g : ℝ → V} {a b : V} {x : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) :
    HasDerivAt (fun t => biv (f t) (g t)) (biv a (g x) + biv (f x) b) x := by
  rw [add_comm]
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B:=biv) (fun _ => hf) (fun _ => hg)

theorem c_biv {α : Type*} [TopologicalSpace α] {f g : α → V}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => biv (f t) (g t)) := (biv.continuous.comp hf).clm_apply hg

theorem recover (W B : V) :
    ⟪W,B⟫ • B + biv W B B = ‖B‖^2 • W := by
  rw [biv_apply,real_inner_self_eq_norm_sq]
  abel

theorem stress_perp (e : ℝ) (B : V) (C : Op V) (a : Anti C) :
    ⟪e • B + C B, B⟫ = e * ‖B‖^2 := by
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,a.null,add_zero]

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Arclength coordinates. The stress W is K_s + 3|K|²T/2,
and F is its derivative. No normal frame or turning number is used. -/
structure Arc (V : Type*) where
  X : ℝ → V
  T : ℝ → V
  K : ℝ → V
  W : ℝ → V
  F : ℝ → V
  F₁ : ℝ → V
  F₂ : ℝ → V
  v : ℝ → ℝ

namespace Arc
variable (p : Arc V)

def e (x : ℝ) := ‖p.K x‖^2/2
def d (x : ℝ) := ‖p.F x‖^2
def Ks (x : ℝ) := p.W x - (3*p.e x) • p.T x
def es (x : ℝ) := ⟪p.K x,p.Ks x⟫
def R (x : ℝ) := biv (p.K x) (p.T x)
def torque (x : ℝ) := biv (p.W x) (p.T x)
def speed (x : ℝ) := ⟪p.K x,p.F x⟫
def Xv (x : ℝ) := p.v x • p.T x - p.F x
def flux (x : ℝ) := ⟪p.W x,p.F x⟫ - ⟪p.K x,p.F₁ x⟫
def energy (L : ℝ) := ∫ x in (0:ℝ)..L, p.e x
def diss (L : ℝ) := ∫ x in (0:ℝ)..L, p.d x

omit [InnerProductSpace ℝ V] in
theorem en (x : ℝ) : 0 ≤ p.e x := by unfold e; positivity
omit [InnerProductSpace ℝ V] in
theorem dn (x : ℝ) : 0 ≤ p.d x := sq_nonneg _

end Arc

structure Curve (p : Arc V) (L : ℝ) : Prop where
  pos : 0 < L
  unit : ∀ x, ‖p.T x‖ = 1
  close : Function.Periodic p.X L
  Xs : ∀ x, HasDerivAt p.X (p.T x) x
  Ts : ∀ x, HasDerivAt p.T (p.K x) x
  Ks : ∀ x, HasDerivAt p.K (p.Ks x) x
  Ws : ∀ x, HasDerivAt p.W (p.F x) x
  Fs : ∀ x, HasDerivAt p.F (p.F₁ x) x
  Fss : ∀ x, HasDerivAt p.F₁ (p.F₂ x) x
  cc : Continuous p.F₂

namespace Curve
variable {p : Arc V} {L : ℝ} (h : Curve p L)
include h

theorem cX : Continuous p.X := continuous_iff_continuousAt.mpr fun x => (h.Xs x).continuousAt
theorem cT : Continuous p.T := continuous_iff_continuousAt.mpr fun x => (h.Ts x).continuousAt
theorem cK : Continuous p.K := continuous_iff_continuousAt.mpr fun x => (h.Ks x).continuousAt
theorem cW : Continuous p.W := continuous_iff_continuousAt.mpr fun x => (h.Ws x).continuousAt
theorem cF : Continuous p.F := continuous_iff_continuousAt.mpr fun x => (h.Fs x).continuousAt
theorem cF₁ : Continuous p.F₁ := continuous_iff_continuousAt.mpr fun x => (h.Fss x).continuousAt
theorem ce : Continuous p.e := (h.cK.norm.pow 2).div_const _
theorem cd : Continuous p.d := h.cF.norm.pow 2
theorem cKs : Continuous p.Ks := h.cW.sub ((h.ce.const_mul _).smul h.cT)
theorem ces : Continuous p.es := h.cK.inner h.cKs
theorem cR : Continuous p.R := c_biv h.cK h.cT
theorem cτ : Continuous p.torque := c_biv h.cW h.cT
theorem cSpeed : Continuous p.speed := h.cK.inner h.cF
theorem cφ : Continuous p.flux := (h.cW.inner h.cF).sub (h.cK.inner h.cF₁)

theorem es (x : ℝ) : HasDerivAt p.e (p.es x) x := by
  apply ((h.Ks x).norm_sq.div_const 2).congr_deriv
  unfold Arc.es
  ring

theorem normal (x : ℝ) : ⟪p.T x,p.K x⟫ = 0 := by
  have a : HasDerivAt (fun y => ‖p.T y‖^2) (0:ℝ) x := by
    simp only [h.unit]
    exact hasDerivAt_const ..
  linarith only [((h.Ts x).norm_sq.unique a)]

theorem pure (x : ℝ) : ⟪p.W x,p.T x⟫ = p.e x := by
  have j := (h.Ts x).inner ℝ (h.Ks x)
  have a : HasDerivAt (fun y => ⟪p.T y,p.K y⟫) (0:ℝ) x := by
    simp only [h.normal]
    exact hasDerivAt_const ..
  have q := j.unique a
  rw [Arc.Ks,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,h.unit,
    real_inner_self_eq_norm_sq,real_inner_comm (p.W x) (p.T x)] at q
  unfold Arc.e at *
  linarith only [q]

theorem es_W (x : ℝ) : p.es x = ⟪p.W x,p.K x⟫ := by
  rw [Arc.es,Arc.Ks,inner_sub_right,real_inner_smul_right,
    real_inner_comm (p.T x) (p.K x),h.normal,real_inner_comm (p.W x) (p.K x)]
  ring

theorem perpendicular (x : ℝ) : ⟪p.F x,p.T x⟫ = 0 := by
  have a : HasDerivAt (fun y => ⟪p.W y,p.T y⟫) (p.es x) x := by
    simp only [h.pure]
    exact h.es x
  have d := ((h.Ws x).inner ℝ (h.Ts x)).unique a
  rw [h.es_W] at d
  linarith only [d]

theorem R_s (x : ℝ) : HasDerivAt p.R (p.torque x) x := by
  apply (d_biv (h.Ks x) (h.Ts x)).congr_deriv
  simp [Arc.Ks,Arc.torque, map_sub, sub_apply]

theorem flux_s (x : ℝ) : HasDerivAt p.flux
    (p.d x + 3*p.e x * ⟪p.T x,p.F₁ x⟫ - ⟪p.K x,p.F₂ x⟫) x := by
  apply (((h.Ws x).inner ℝ (h.Fs x)).sub ((h.Ks x).inner ℝ (h.Fss x))).congr_deriv
  rw [Arc.Ks,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,Arc.d]
  ring
end Curve

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

theorem periodic_d {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {a b : ℝ → G}
    {L : ℝ} (pa : Function.Periodic a L) (da : ∀ x, HasDerivAt a (b x) x) :
    Function.Periodic b L := by
  intro x
  have q := (da (x+L)).comp_add_const x L
  rw [show (fun y => a (y+L)) = a from funext pa] at q
  exact q.unique (da x)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Curve
variable {p : Arc V} {L : ℝ} (h : Curve p L)
include h

theorem pT : Function.Periodic p.T L := periodic_d h.close h.Xs
theorem pK : Function.Periodic p.K L := periodic_d h.pT h.Ts
theorem pe : Function.Periodic p.e L := by intro x; unfold Arc.e; rw [h.pK]
theorem pKs : Function.Periodic p.Ks L := periodic_d h.pK h.Ks
theorem pW : Function.Periodic p.W L := by
  intro x
  have a := h.pKs x
  rw [Arc.Ks,Arc.Ks,h.pT,h.pe] at a
  exact sub_left_inj.mp a

theorem pF : Function.Periodic p.F L := periodic_d h.pW h.Ws
theorem pF₁ : Function.Periodic p.F₁ L := periodic_d h.pF h.Fs
theorem pd : Function.Periodic p.d L := by intro x; unfold Arc.d; rw [h.pF]
theorem pR : Function.Periodic p.R L := by intro x; unfold Arc.R; rw [h.pK,h.pT]
theorem pτ : Function.Periodic p.torque L := by intro x; unfold Arc.torque; rw [h.pW,h.pT]
theorem pSpeed : Function.Periodic p.speed L := by intro x; unfold Arc.speed; rw [h.pK,h.pF]
theorem pφ : Function.Periodic p.flux L := by
  intro x
  unfold Arc.flux
  rw [h.pW,h.pF,h.pK,h.pF₁]

theorem F₁_dot (x : ℝ) : ⟪p.T x,p.F₁ x⟫ = -p.speed x := by
  have v : HasDerivAt (fun s => ⟪p.F s,p.T s⟫) (0:ℝ) x := by
    simp only [h.perpendicular]
    exact hasDerivAt_const ..
  have d := ((h.Fs x).inner ℝ (h.Ts x)).unique v
  rw [real_inner_comm (p.K x) (p.F x),real_inner_comm (p.T x) (p.F₁ x)] at d
  unfold Arc.speed
  linarith

theorem W_dot (x : ℝ) : ⟪p.K x,p.Ks x⟫ = ⟪p.W x,p.K x⟫ := h.es_W x

theorem Ks_dot (x : ℝ) : ⟪p.Ks x,p.T x⟫ = -(2*p.e x) := by
  rw [Arc.Ks,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,h.unit,h.pure]
  ring

theorem dSpeed (x : ℝ) : HasDerivAt p.speed
    (⟪p.K x,p.F₁ x⟫ + ⟪p.Ks x,p.F x⟫) x := (h.Ks x).inner ℝ (h.Fs x)

theorem W_floor (x : ℝ) : p.e x ≤ ‖p.W x‖ := by
  have v := real_inner_le_norm (p.W x) (p.T x)
  rwa [h.unit,mul_one,h.pure] at v

theorem zero_displacement [CompleteSpace V] :
    (∫ x in (0:ℝ)..L, p.T x) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.Xs x)
    (h.cT.intervalIntegrable ..)]
  simpa only [zero_add,sub_eq_zero] using h.close 0

end Curve

end

end LengthGrowth.Scale
