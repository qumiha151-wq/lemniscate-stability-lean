import SolitonClassification.MomentEncode
import SolitonClassification.MomentFrenet

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {b : Label → ℝ} {z : ℝ → Slot → ℝ}

def atLength (b : Label → ℝ) (z : ℝ → Slot → ℝ) (s : ℝ) := z (s / b .len)

namespace Loop
variable (d : Loop b z)
include d

theorem space_law (i : Slot) (s : ℝ) :
    HasDerivAt (fun t => atLength b z t i) (field (1/2:ℝ) b (atLength b z s) i) s := by
  apply ((d.law i _).comp s ((hasDerivAt_id' s).div_const (b .len))).congr_deriv
  simp only [rhs,atLength]
  field_simp [d.pos.ne']

theorem space_period (i : Slot) :
    Function.Periodic (fun t => atLength b z t i) (b .len) := by
  intro s
  simp only [atLength]
  rw [add_div,div_self d.pos.ne',d.period]

theorem space_smooth (i : Slot) : ContDiff ℝ ∞ (fun t => atLength b z t i) :=
  (d.smooth i).comp (contDiff_id.div_const _)

theorem last_smooth :
    ContDiff ℝ ∞ (fun t => last (1/2:ℝ) b (atLength b z t)) := by
  have h := d.space_smooth
  unfold last
  fun_prop

/-- The immersion carries the original arclength period. -/
def curve (d : Loop b z) : ClosedUnitFrenetCurve where
  period := b .len
  period_pos := d.pos
  x s := atLength b z s .x
  y s := atLength b z s .y
  tx s := atLength b z s .tx
  ty s := atLength b z s .ty
  k s := atLength b z s .k
  v s := atLength b z s .v
  w s := last (1/2:ℝ) b (atLength b z s)
  dx := d.space_law .x
  dy := d.space_law .y
  dtx := d.space_law .tx
  dty := d.space_law .ty
  dk := d.space_law .k
  dv := d.space_law .v
  continuous_w := d.last_smooth.continuous
  unit _ := d.unit _
  periodic_x := d.space_period .x
  periodic_y := d.space_period .y
  periodic_tx := d.space_period .tx
  periodic_ty := d.space_period .ty
  periodic_k := d.space_period .k
  periodic_v := d.space_period .v

theorem fit :
    Fits d.curve (b .dil) (b .rot) (b .dx) (b .dy) := by
  intro s
  rw [d.curve.positionForce_eq]
  simp only [ClosedUnitFrenetCurve.force,ClosedUnitFrenetCurve.normalSupport,
    ClosedUnitFrenetCurve.tangentSupport,curve,last]
  ring

def record (d : Loop b z) : Marked := ⟨d.curve,b .dil,b .rot,b .dx,b .dy,d.fit⟩

theorem original : d.record.data=b ∧ d.record.travel=z := by
  constructor
  · funext i
    cases i <;> rfl
  · funext t i
    have e : atLength b z (t*b .len) = z t := by
      rw [atLength,mul_div_cancel_right₀ _ d.pos.ne']
    cases i <;> exact congrFun e _

theorem code_record : d.record.code = value (samples b z) := by
  rw [Marked.code,Marked.coordinates,d.original.1,d.original.2]

end Loop

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Loop.space_smooth
#print axioms ClosedSimilarity.ShapeMoments.Loop.fit
#print axioms ClosedSimilarity.ShapeMoments.Loop.original
#print axioms ClosedSimilarity.ShapeMoments.Loop.code_record
