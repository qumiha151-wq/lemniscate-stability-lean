import Migration.Carrier.WaveFlow.TemporalTaylor

/-! # Differentiating the exact operators on both modulated profiles -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
namespace Slow
namespace Time
open Frequency
open scoped BoundedContinuousFunction
open Axis
variable {b : Box} {z : Space} {f g : Fn} {r : ℝ}
variable {F G : Field} {n : ℕ}

def value (F : Field) : Fn := fun z r => val (F z.1) r z.2

theorem value_fast (F : Field) (z : Space) (r : ℝ) :
    fast.diff (value F) z r = deriv (val (F z.1) r) z.2 := rfl

theorem value_step (h : Small b.K b.δ F) (e : b.inside z) (r : ℝ) :
    Axis.step.diff (value F) z r = value (dh F) z r :=
  (val_h (Box.smooth e h) r z.2).deriv

theorem value_slow (h : Small b.K b.δ F) (e : b.inside z) (r : ℝ) :
    slow.diff (value F) z r = value (ds F) z r :=
  (val_s (Box.smooth e h) r z.2).deriv

theorem Regular.slow (a : Regular b n (value F)) (d : Small b.K b.δ F) :
    Regular b n (value (ds F)) :=
  (a.diff Axis.slow).congr fun _ e r _ => value_slow d e r

theorem Regular.sum (a : Regular b n (value F)) (d : Regular b n (value G)) :
    Regular b n (value (fun z => F z + G z)) :=
  (a.add d).congr fun z _ r _ => by simp only [value,Pi.add_apply,val,map_add]

theorem Regular.factor (a : Regular b n (value F)) {c : Point → ℝ} (d : ContDiff ℝ ∞ c) :
    Regular b n (value (fun z => c z • F z)) :=
  (a.scale d).congr fun z _ r _ => by simp only [value,Time.scale,val,Graph.sc_view]

theorem Regular.weighted {β : ℝ → ℝ} (a : Regular b n (value F)) (d : Small b.K b.δ F)
    (u : ContDiff ℝ ∞ β) : Regular b n (value (massJet β F)) :=
  (a.slow d).sum (a.factor (contDiff_const.mul (u.comp contDiff_snd.snd)))

def divField (β : ℝ → ℝ) (F : Field) : Fn :=
  fast.diff (value F) + scale (fun z => z.2.1) (value (massJet β F))

theorem Regular.divField {β : ℝ → ℝ} (a : Regular b n (value F)) (d : Small b.K b.δ F)
    (u : ContDiff ℝ ∞ β) : Regular b n (Time.divField β F) :=
  (a.diff fast).add ((a.weighted d u).scale contDiff_snd.fst)

theorem div_step {β : ℝ → ℝ} (u : ContDiff ℝ ∞ β)
    (h : Small b.K b.δ F) {l q x : ℝ} (e : b.inside ((l,0,q),x)) (r : ℝ) :
    Axis.step.diff (divField β F) ((l,0,q),x) r =
      deriv (val (dh F (l,0,q)) r) x + val (massJet β F (l,0,q)) r x := by
  have d := (jet 1 (-r) x).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (h_partial ((Box.smooth e h).differentiableAt (by simp))).differentiableAt.hasDerivAt
  have k := val_h (Box.smooth e (h.massJet_smooth u)) r x
  have j := Patch.increment d k.differentiableAt
  have w (v : Waves) : deriv (val v r) x = jet 1 (-r) x v := (jet_deriv 0 _ _ _).deriv
  change deriv (fun t => deriv (val (F (l,t,q)) r) x +
    t*val (massJet β F (l,t,q)) r x) 0 = _
  simp only [w]
  exact j.deriv

theorem mass_error {β : ℝ → ℝ} (u : ContDiff ℝ ∞ β)
    (h : Small b.K b.δ F) (e : b.inside z) (r : ℝ) :
    error (divField β F) z r = massRem β F z.1.1 z.1.2.1 z.1.2.2 r z.2 := by
  rcases z with ⟨⟨l,y,q⟩,x⟩
  have j := div_step u h (Box.at_zero e) r
  rw [error,Pi.sub_apply,Pi.sub_apply,linear,Pi.add_apply,Pi.add_apply,freeze,
    scale,freeze,move,j,massRem,Patch.derivative_rem]
  simp only [divField,Pi.add_apply,value_fast,scale,value]
  ring

end Time
end Slow

end

/-! ## Recovering the full regularity of the ratio, strain and current from height and density -/

section
namespace Slow
open Frequency Time
namespace Patch
namespace Positive
variable {S : Patch} {d : Field} {ε : ℝ} (p : S.Positive d ε)
variable {n : ℕ}

def domain : Box := ⟨S.K,ε,S.run.compact,p.pos⟩

theorem y_base : Basic p.domain (value S.Y) :=
  .wave 0 (S.Y_small.restrict p.le)

theorem v_base : Basic p.domain (value S.V) :=
  .wave 0 (S.V_small.restrict p.le)

theorem X_regular (a : Regular p.domain n (value S.Y)) : Regular p.domain n (value S.X) := by
  apply (a.diff .fast).congr
  rintro ⟨⟨l,h,q⟩,x⟩ _ r hr
  exact (S.Y_x l h q hr x).deriv

theorem drift_regular {F : Field} (a : Regular p.domain n (value F))
    (h : Small S.K ε F) : Regular p.domain n (value (S.drift F)) :=
  (a.slow h).sum (a.factor (S.run.b.comp contDiff_snd.snd))

theorem slope_regular (a : Regular p.domain n (value S.Y)) :
    Regular p.domain n (value S.slope) :=
  (p.X_regular a).sum ((p.drift_regular a (S.Y_small.restrict p.le)).factor contDiff_snd.fst)

theorem slopeX_regular (a : Regular p.domain n (value S.Y)) :
    Regular p.domain n (value S.slopeX) := by
  apply ((p.slope_regular a).diff .fast).congr
  rintro ⟨⟨l,h,q⟩,x⟩ e r hr
  exact (S.slope_x (e.1.le.trans p.le) e.2.1.le (interior_subset e.2.2) hr x).deriv

theorem bend_regular (a : Regular p.domain n (value S.Y)) :
    Regular p.domain n (value S.bend) :=
  (p.slopeX_regular a).sum
    ((p.drift_regular (p.slope_regular a) (S.slope_small.restrict p.le)).factor contDiff_snd.fst)

theorem ratio_regular (a : Regular p.domain n (value S.Y)) (c : Regular p.domain n (value S.V)) :
    Regular p.domain n (value d) := by
  have h := (p.slope_regular a).invSq
  apply (h.add (h.product c)).congr
  rintro ⟨⟨l,u,q⟩,x⟩ e r _
  have i := p.toRatio.ratio_exact (l:=l) (h:=u) (q:=q)
    e.1.le e.2.1.le (interior_subset e.2.2) r x
  simp only [timesOne,invSq,value,Pi.add_apply,Pi.mul_apply]
  rw [div_eq_mul_inv] at i
  linear_combination -i

theorem strain_regular (a : Regular p.domain n (value S.Y)) (c : Regular p.domain n (value S.V)) :
    Regular p.domain n (value (strain d)) := by
  have h := p.ratio_regular a c
  apply (h.add ((h.mul h).scale (c:=fun _ => 1/2) contDiff_const)).congr
  intro z _ r _
  simp only [Time.scale,Time.value,strain,val,Pi.add_apply,Pi.mul_apply,map_add,
    Graph.sc_view,view_times]

theorem current_regular (a : Regular p.domain n (value S.Y)) (c : Regular p.domain n (value S.V)) :
    Regular p.domain n (value (S.current d)) := by
  have h := p.strain_regular a c
  apply (c.product (h.divField (strain_small p.small) S.run.b)).congr
  rintro ⟨⟨l,u,q⟩,x⟩ e r hr
  have i := p.toRatio.current_exact (l:=l) (h:=u) (q:=q)
    e.1.le e.2.1.le (interior_subset e.2.2) hr x
  simp only [timesOne,divField,Pi.add_apply,Pi.mul_apply,value_fast,scale,value,i]
  ring

end Positive
end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.div_step
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.mass_error
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.bend_regular
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.current_regular
