import Migration.Carrier.WaveFlow.AnalyticProfiles

/-! # Polynomial residual and analytic forcing of the elastic graph -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

/-- Multiplication by one plus a decaying wave, without adjoining constants. -/
def plusOne (p q : Waves) := q + times p q

theorem view_plusOne (p q : Waves) (t x : ℝ) :
    view t x (plusOne p q) = (1 + view t x p) * view t x q := by
  rw [plusOne,map_add,view_times,add_mul,one_mul]

theorem plusOne_zero (q : Waves) : plusOne 0 q = q := by simp [plusOne]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : E → Waves}
variable {l : ℕ∞ω}

private theorem smooth_bilin {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] F) {r s : E → F} (hr : ContDiff ℝ l r) (hs : ContDiff ℝ l s) :
    ContDiff ℝ l (fun y => B (r y) (s y)) :=
  B.isBoundedBilinearMap.contDiff.comp (hr.prodMk hs)

@[fun_prop] theorem times_diff (hp : ContDiff ℝ l p) (hq : ContDiff ℝ l q) :
    ContDiff ℝ l (fun y => times (p y) (q y)) :=
  smooth_bilin (F:=Waves) times hp hq

@[fun_prop] theorem plusOne_diff (hp : ContDiff ℝ l p) (hq : ContDiff ℝ l q) :
    ContDiff ℝ l (fun y => plusOne (p y) (q y)) := hq.add (times_diff hp hq)

end

namespace Graph

def poly (B p q r s H : Waves) : Waves :=
  let D := plusOne B
  let T := times p (times p (D (D s)))
  let Q := times q (times q q)
  T + D T + (10:ℝ) • times p (D (times q r)) + (5/2:ℝ) • Q -
    (15:ℝ) • times B Q + (H - D (D (D (D H))))

theorem poly_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B p q r s H : E → Waves}
    (b : ContDiff ℝ ω B) (i : ContDiff ℝ ω p) (j : ContDiff ℝ ω q)
    (k : ContDiff ℝ ω r) (l : ContDiff ℝ ω s) (m : ContDiff ℝ ω H) :
    ContDiff ℝ ω (fun u => poly (B u) (p u) (q u) (r u) (s u) (H u)) := by
  have D {f : E → Waves} (e : ContDiff ℝ ω f) := plusOne_diff b e
  have T := times_diff i (times_diff i (D (D l)))
  have Q := times_diff j (times_diff j j)
  exact ((((T.add (D T)).add ((contDiff_const (c:=(10:ℝ))).smul
    (times_diff i (D (times_diff j k))))).add
    ((contDiff_const (c:=(5/2:ℝ))).smul Q)).sub
    ((contDiff_const (c:=(15:ℝ))).smul (times_diff b Q))).add
    (m.sub (D (D (D (D m)))))

def RHS (z p q r s : ℝ) :=
  let B := z*p^2
  let D := 1+B
  (2+B)*p^2*D^2*s + 10*p*D*q*r + (5/2-15*B)*q^3

theorem sc_view (c : ℝ) (u : Waves) (t x : ℝ) :
    view t x (c • u) = c * view t x u := map_smul (view t x) c u

theorem poly_value (z : ℝ) (p q r s H : Waves) (t x : ℝ) :
    view t x (poly (z • times p p) p q r s H) =
      RHS z (view t x p) (view t x q) (view t x r) (view t x s) +
      (1-(1+z*(view t x p)^2)^4)*view t x H := by
  simp only [poly,RHS,map_add,map_sub,sc_view,view_times,view_plusOne]
  ring

abbrev shape (j : ℕ) (hj : j≤4) := Law.beam.shape (by decide) j hj
abbrev path := Law.beam.profile (by decide)

def source (z : ℝ) (H : Waves) :=
  let p := shape 1 (by decide) z H
  poly (z • times p p) p (shape 2 (by decide) z H) (shape 3 (by decide) z H)
    (shape 4 le_rfl z H) H

theorem source_diff : ContDiff ℝ ω (fun u : ℝ × Waves => source u.1 u.2) := by
  have h (j : ℕ) (hj : j≤4) : ContDiff ℝ ω
      (fun u : ℝ × Waves => shape j hj u.1 u.2) :=
    Law.beam.shape_smooth (by decide) hj contDiff_fst contDiff_snd
  have p := h 1 (by decide)
  exact poly_diff (contDiff_fst.smul (times_diff p p)) p (h 2 (by decide)) (h 3 (by decide))
    (h 4 le_rfl) contDiff_snd

theorem source_zero (H : Waves) : source 0 H = source 0 0 := by
  simp only [source,shape,Law.shape,zero_smul,add_zero,poly,plusOne_zero,sub_self]

theorem branch : ∃ H : ℝ → Waves, H 0 = source 0 0 ∧ ContDiffAt ℝ ω H 0 ∧
    ∀ᶠ z in 𝓝 (0:ℝ), H z = source z (H z) :=
  coefficient_branch source source_diff _ source_zero

end Graph

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.poly_value
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.branch
