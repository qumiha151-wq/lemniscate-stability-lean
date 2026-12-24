import SolitonClassification.Spiral.OutgoingDiameter

/-! # Exact scaling and compactness at the marked section -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

open Ray (fade_pos fade_le fade_power)
namespace Arc
variable (w : Arc L A q K)

/-- Arc length on the fast scale, centered at the marked end of the outgoing arc. -/
def station (t : ℝ) := w.R^3 + t/w.R

def zoom (t : ℝ) : Vector4 :=
  ![w.x.k (w.station t)/w.R, w.x.v (w.station t)/w.R^2,
    -F w.x (w.station t)/w.R^3,G w.x (w.station t)/w.R^3]

@[simp] theorem station_zero : w.station 0=w.R^3 := by simp [station]

theorem station_d (t : ℝ) : HasDerivAt w.station (1/w.R) t :=
  ((hasDerivAt_id' t).div_const w.R).const_add _

theorem zoom_d : Solves (driven (1/w.R^4) (w.b/w.R^4)) w.zoom := by
  intro t
  have p := w.pos
  have k := (w.x.dk _).comp t (w.station_d t)
  have v := (bend w.x _).comp t (w.station_d t)
  have f := (dF w.x _).comp t (w.station_d t)
  have g := (dG w.x _).comp t (w.station_d t)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (k.div_const w.R).congr_deriv
    simp [driven,zoom]
    field_simp
  · apply (v.div_const (w.R^2)).congr_deriv
    simp [driven,zoom]
    field_simp
    ring
  · apply (f.neg.div_const (w.R^3)).congr_deriv
    simp [driven,zoom]
    field_simp
    ring
  · apply (g.div_const (w.R^3)).congr_deriv
    simp [driven,zoom]
    field_simp
    ring

theorem zoom_eq : w.zoom = travel (1/w.R^4) (w.b/w.R^4) (w.zoom 0) :=
  unique w.zoom_d rfl

end Arc

end

/-! ## Precompactness of the data on the marked section -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le)
open Ray.Jet
variable {B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}

def originJet (p : Vector4) : Jet := ⟨p 0,p 1,-p 2,p 3-1⟩

theorem origin_small (p : Vector4) (h : (originJet p).W≤1) : ‖p‖≤2 := by
  have a := (originJet p).EW.trans h
  have d : (originJet p).d^2 ≤ 1 := by
    unfold W at h
    linarith only [h,(originJet p).E0]
  have i (x : ℝ) (v : x^2≤1) : |x|≤1 :=
    le_of_sq_le_sq (by rw [sq_abs,one_pow];exact v) zero_le_one
  have k := i _ ((originJet p).parts.1.trans a)
  have v := i _ ((originJet p).parts.2.1.trans a)
  have f := i _ ((originJet p).parts.2.2.trans a)
  have g := i _ d
  simp only [originJet,abs_neg] at k v f g
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro j
  rw [Real.norm_eq_abs]
  fin_cases j
  · exact k.trans (by norm_num)
  · exact v.trans (by norm_num)
  · exact f.trans (by norm_num)
  · change |p 3|≤2
    rw [abs_le] at g ⊢
    constructor <;> linarith

theorem Arc.tip_jet (w : Arc L A q K) : originJet (w.zoom 0) = jet w.x w.R := by
  simp [originJet,Arc.zoom,jet,neg_div]

theorem Arc.seed_bound (w : Arc L A q K) : ‖w.zoom 0‖≤2 := by
  apply origin_small
  rw [w.tip_jet]
  linarith only [w.strip.bound (right_mem_Icc.mpr w.order),
    pow_le_pow_left₀ w.box.height.le w.box.small 2]

structure Match (z : ℕ → Arc L A q K) (B : ℝ) (p : Vector4) : Prop extends Far z B where
  seed : Tendsto (fun n => (z n).zoom 0) atTop (𝓝 p)

theorem Far.compact (e : Far z B) : ∃ p φ, StrictMono φ ∧ Match (z ∘ φ) B p := by
  obtain ⟨v,_,φ,h,k⟩ := (isCompact_closedBall (0:Vector4) 2).tendsto_subseq
    (x := fun n => (z n).zoom 0) (fun n => by simpa using (z n).seed_bound)
  exact ⟨v,φ,h,e.sub h.tendsto_atTop,k⟩

end

/-! ## Convergence to a complete autonomous orbit at all finite fast times -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le)
open Ray.Jet
variable {B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}

abbrev ice (p : Vector4) := travel 0 0 p

namespace Match
variable (e : Match z B p)
include e

theorem sub {φ : ℕ → ℕ} (h : Tendsto φ atTop atTop) : Match (z ∘ φ) B p :=
  ⟨e.toFar.sub h,e.seed.comp h⟩

theorem zoom {y : ℕ → ℝ} (h : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => (z n).zoom (y n)) atTop (𝓝 (ice p t)) := by
  have k := e.toFar.power (i:=4) (by decide)
  have v := (k.const_div_atTop 1).prodMk_nhds
    ((e.toFar.speed_zero.div_atTop k).prodMk_nhds e.seed)
  have d := (travel_c.tendsto _).comp (v.prodMk_nhds h)
  apply d.congr
  intro n
  exact congrFun (z n).zoom_eq.symm _

theorem value (t : ℝ) : Tendsto (fun n => (z n).zoom t) atTop (𝓝 (ice p t)) :=
  e.zoom tendsto_const_nhds

theorem section_value : (originJet (ice p 0)).u = q := by
  have c : Continuous (fun v : Vector4 => (originJet v).u) := by
    simp only [originJet,Ray.Jet.u]
    fun_prop
  have v := (c.tendsto _).comp (e.value 0)
  apply tendsto_nhds_unique v
  apply tendsto_const_nhds.congr
  intro n
  change q = (originJet ((z n).zoom 0)).u
  rw [(z n).tip_jet]
  exact (z n).mark.tip.symm

end Match

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Arc.zoom_d
#print axioms ClosedSimilarity.Limits.Spiral.Arc.zoom_eq
#print axioms ClosedSimilarity.Limits.Spiral.Arc.seed_bound
#print axioms ClosedSimilarity.Limits.Spiral.Far.compact
#print axioms ClosedSimilarity.Limits.Spiral.Match.zoom
#print axioms ClosedSimilarity.Limits.Spiral.Match.section_value
