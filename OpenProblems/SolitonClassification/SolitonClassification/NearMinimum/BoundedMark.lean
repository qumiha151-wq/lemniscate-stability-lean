import SolitonClassification.NearMinimum.RadialMark

/-! # Bounded unscaled jets and the slow position of every mark -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

namespace MarkedReturn
variable (g : MarkedReturn P Y W y)
include g

theorem bounded : ∃ M : ℝ, ∀ᶠ n in atTop, width (P n) (y n)≤M := by
  by_contra! h
  have l (m : ℕ) : ∃ n, m≤n ∧ Spiral.Start (Local.field P y n) ∧
      (m:ℝ)<width (P n) (y n) :=
    (frequently_atTop.mp (g.test.starts.and_frequently (h m))) m
  choose u r b w using l
  have i := tendsto_atTop_mono r tendsto_id
  have j : Tendsto (fun n => width (P (u n)) (y (u n))) atTop atTop :=
    tendsto_atTop_mono (fun n => (w n).le) tendsto_natCast_atTop_atTop
  have k : Tendsto (fun n => (Local.field P y (u n)).h) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp j
  obtain ⟨v,c,Y',W',a⟩ := open_compact (z:=Local.field P y ∘ u) b (g.test.gen.comp i) k
  exact (g.sub (i.comp c.tendsto_atTop)).impossible a

theorem position : ∃ M : ℝ, ∀ᶠ n in atTop, ‖(P n).X (y n)‖≤M := by
  obtain ⟨M,k⟩ := g.bounded
  exact ⟨M,k.mono fun _ l => (le_max_left _ _).trans ((le_max_right _ _).trans l)⟩

end MarkedReturn

end

/-! ## A compact set for the unscaled data at the radial mark -/

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

theorem small_jet (h : width p x≤M) (d : ‖p.D‖≤2) : ‖jet p x‖≤2*M^2 := by
  have m := (one_le _ _).trans h
  have a : ‖p.X x‖≤M := (le_max_left _ _).trans ((le_max_right _ _).trans h)
  have b : √(Radius.stress p.c x)≤M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans h)
  have k : (p.c.k x^2/2)^2+p.c.v x^2≤(M^2)^2 :=
    (Real.sqrt_le_iff.mp (Real.sqrt_le_iff.mp b).2).2
  have w : p.orbit.F x^2+p.orbit.G x^2≤(2*M)^2 := by
    have u := load_norm (jet p x)
    rw [Spiral.Frame.lengthSq,jet_eq] at u
    change _=(-p.orbit.F x)^2+p.orbit.G x^2 at u
    rw [neg_sq] at u
    rw [←u,←jet_eq,load_size]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul d a (norm_nonneg _) (by norm_num)) _
  rw [pi_norm_le_iff_of_nonneg (by positivity : 0≤2*M^2)]
  intro j
  rw [jet_eq,Real.norm_eq_abs]
  have i : p.c.k x^2/2≤M^2 := le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg _)).trans k) (by positivity)
  have y : 2*M≤2*M^2 := by nlinarith only [m]
  fin_cases j
  · change |p.c.k x|≤_
    nlinarith only [y,i,m,sq_abs (p.c.k x),sq_nonneg (|p.c.k x|-2)]
  · change |p.c.v x|≤_
    exact (le_of_sq_le_sq (by rw [sq_abs];linarith only [k,sq_nonneg (p.c.k x^2/2)])
      (sq_nonneg M)).trans (by nlinarith)
  · change |-p.orbit.F x|≤_
    rw [abs_neg]
    exact (le_of_sq_le_sq (by rw [sq_abs];linarith only [w,sq_nonneg (p.orbit.G x)])
      (show 0≤2*M by linarith)).trans y
  change |p.orbit.G x|≤_
  exact (le_of_sq_le_sq (by rw [sq_abs];linarith only [w,sq_nonneg (p.orbit.F x)])
    (show 0≤2*M by linarith)).trans y

theorem MarkedReturn.compact (g : MarkedReturn P Y W y) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ‖jet (P n) (y n)‖≤M := by
  obtain ⟨M,h⟩ := g.bounded
  have i := g.test.gen.norm
  rw [norm_one] at i
  exact ⟨2*M^2,(h.and (i.eventually_lt_const one_lt_two)).mono fun _ k =>
    small_jet k.1 k.2.le⟩

end

/-! ## A fixed slow interval and the physical origin of the returning radius -/

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

def middle := halfTime+D
def anchor := halfTime+D*ρ/2
def atSlow (p : Profile) (x : ℝ) := (x-p.o)/p.A

theorem anchor_lt : anchor<middle := by
  have h : ρ<2 := by unfold ρ;norm_num
  unfold anchor middle
  linarith only [mul_lt_mul_of_pos_left h D_pos]

theorem anchor_gt : halfTime<anchor := by
  have h := mul_pos D_pos ρ_pos
  unfold anchor
  linarith

theorem twice_middle : minLength=2*middle := rfl

theorem middle_lt : middle<minLength-anchor := by
  rw [twice_middle]
  linarith only [anchor_lt]

theorem head_eq (p : Profile) : head p=p.arcAt anchor := by
  rw [head,clock,parameter,anchor]
  ring_nf

theorem tail_eq (p : Profile) : tail p=p.arcAt (p.length-anchor) := by
  rw [tail,clock,parameter,show p.length-anchor= -anchor+p.length by ring,p.arcAt_period,anchor]
  ring_nf

theorem inverse (p : Profile) (x : ℝ) : p.arcAt (atSlow p x)=x := by
  rw [Profile.arcAt,atSlow,mul_div_cancel₀ _ p.Ap.ne'];ring

theorem core_at : p.arcAt s ∈ core p ↔ s∈Icc anchor (p.length-anchor) := by
  have h : StrictMono p.arcAt := fun a b v =>
    add_lt_add_right (mul_lt_mul_of_pos_left v p.Ap) _
  rw [core,head_eq,tail_eq,mem_Icc,mem_Icc,h.le_iff_le,h.le_iff_le]

theorem in_slow : atSlow p x ∈ Icc anchor (p.length-anchor) ↔ x ∈ core p := by
  rw [←core_at,inverse]

theorem interior (h : t∈Icc anchor (minLength-anchor)) :
    t∈Icc halfTime (halfTime+2*D) := by
  refine ⟨anchor_gt.le.trans h.1,?_⟩
  have m := h.2
  rw [minLength] at m
  linarith only [m,anchor_gt]

end

/-! ## Uniform linear limit on the entire interior radial return -/

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

theorem position_core (h : Short P Y W) (i : 0<ε) :
    ∀ᶠ n in atTop, ∀ t∈Icc anchor ((P n).length-anchor),
      dist ((P n).slow.Y t) (↑(middle-t:ℝ)*W 0)<ε := by
  apply on_intervals tendsto_const_nhds (h.length.sub_const _)
  intro φ j t v y _ k
  have a := (h.conv.pos t).comp (j.prodMk k)
  have b := ((k.const_sub middle).ofReal).mul_const (W 0)
  rw [(h.back _ (interior v)).1] at a
  have g := a.dist b
  change Tendsto _ _ (𝓝 (dist (↑(middle-t:ℝ)*W 0) (↑(middle-t:ℝ)*W 0))) at g
  rw [dist_self] at g
  exact g.eventually_lt_const i

theorem displace (h : Short P Y W) (j : ∀ᶠ n in atTop, y n∈core (P n)) :
    Tendsto (fun n => (P n).X (y n)/(P n).A-↑(middle-atSlow (P n) (y n):ℝ)*W 0)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero,Metric.tendsto_nhds]
  intro ε e
  filter_upwards [j,position_core h e] with n k x
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _),←dist_eq_norm]
  have u := x _ (in_slow.mpr k)
  change dist ((P n).X ((P n).arcAt _)/(P n).A) _ < ε at u
  rwa [inverse] at u

namespace MarkedReturn
variable (g : MarkedReturn P Y W y)
include g

theorem center_limit : Tendsto (fun n => atSlow (P n) (y n)) atTop (𝓝 middle) := by
  obtain ⟨M,l⟩ := g.position
  have a : Tendsto (fun n => (P n).X (y n)/(P n).A) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x:=M)).div_atTop g.small.high)
    filter_upwards [l] with n h
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (P n).Ap]
    exact div_le_div_of_nonneg_right h (P n).Ap.le
  have b := (a.sub (displace (y:=y) g.short (Eventually.of_forall fun n => (g.mark n).1))).norm
  simp only [sub_sub_cancel,sub_zero,norm_zero,norm_mul,g.short.peak,mul_one,Complex.norm_real,
    Real.norm_eq_abs] at b
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq,abs_sub_comm _ middle]
  exact b

end MarkedReturn

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.bounded
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.position
#print axioms ClosedSimilarity.Limits.NearMinimum.small_jet
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.compact
#print axioms ClosedSimilarity.Limits.NearMinimum.anchor_lt
#print axioms ClosedSimilarity.Limits.NearMinimum.core_at
#print axioms ClosedSimilarity.Limits.NearMinimum.in_slow
#print axioms ClosedSimilarity.Limits.NearMinimum.position_core
#print axioms ClosedSimilarity.Limits.NearMinimum.displace
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.center_limit
