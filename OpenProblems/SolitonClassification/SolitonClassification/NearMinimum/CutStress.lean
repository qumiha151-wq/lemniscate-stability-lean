import SolitonClassification.NearMinimum.HalfPhaseMatch

/-! # Uniform stress control in the arclength coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

open Excess
open Ray (endTime)
open Radial (family stars run clockScaled clockPhase)
variable {P : ℕ → Profile} {y u j f r : ℕ → ℝ} {Y W : ℝ → ℂ} {v w : Vector4}
variable {N : ℕ → ℕ} {e σ τ q S T S' T' t s : ℝ} {i : e^2=1}

open Spiral.Frame
variable {C H M x z : ℝ} {φ : ℕ → ℕ} {Z : ℕ → Layer}
namespace ArcBand
variable (d : Radial.Selected P Y W y i f v σ q u)
include d

theorem extend (p : 0<T) (h : T<endTime) :
    Track (endArc P e i) (ρ/2) T f v := by
  have l := d.last.track.toMarked
  exact ⟨l,l.toFront,p,h,fun _ j =>
    d.center.short.norm_load i ⟨j.1,j.2.trans h.le⟩,
    fun _ j => d.center.short.weight i ⟨j.1,j.2.trans h.le⟩⟩

/-- The old sphere and the signed cut are separated by at most a bounded
inner time. If the gap diverged, every finite interval through the cut
would remain near the axis. -/
theorem lag : ∃ K>0, ∀ᶠ n in atTop, -K≤(endArc P e i n).lag (f n) (u n) := by
  obtain ⟨w,l,g⟩ := d.limit
  have m : w≠Spiral.axis := by
    intro r
    have k := (Radial.inlet_data l).1
    simp [Excess.flip,r,Spiral.axis] at k
  by_contra! h
  choose φ k using fun n : ℕ =>
    ((h (n+1) (by positivity)).and_eventually (eventually_ge_atTop n)).exists
  have a : Tendsto φ atTop atTop := tendsto_atTop_mono (fun n => (k n).2) tendsto_id
  have b := d.sub a
  have r := b.toSide.before (b.between.mono fun _ v => v.2) b.approach (g.comp a)
  obtain ⟨s,t⟩ := r.finite_past m
  obtain ⟨n,j,l⟩ := (t.and_eventually (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (-s)))).exists
  change s≤(endArc P e i (φ n)).lag (f (φ n)) (u (φ n)) at j
  linarith only [j,l,(k n).1]

end ArcBand
end Cubic

end

/-! ## Transfer the linear stress lower estimate to the signed cut -/

section
open Spiral PhaseOrder
namespace Cubic

open Excess
open Ray (endTime)
open Radial (family stars run clockScaled clockPhase)
variable {P : ℕ → Profile} {y u j f r : ℕ → ℝ} {Y W : ℝ → ℂ} {v w : Vector4}
variable {N : ℕ → ℕ} {e σ τ q S T S' T' t s : ℝ} {i : e^2=1}

open Spiral.Frame
variable {C H M x z : ℝ} {φ : ℕ → ℕ} {Z : ℕ → Layer}
theorem translate_zoom (l : Layer) (f u x : ℝ) :
    l.zoom f (l.lag f u+x)=l.zoom u x := by
  rw [Layer.zoom,Layer.zoom,mul_add,←add_assoc,l.exact_time]

theorem shift_band {l : Layer} {f u : ℝ} (k : 0<H) (a : -H≤l.lag f u)
    (b : x∈Icc (2*(H+M)) (l.lag u T)) (c : 0<M)
    (h : ∀ r∈Icc M (l.lag f T), Band (cover T) l.rate l.pitch (l.zoom f r) ∧
      r ≤ Excess.factor T*mag (l.zoom f r)) :
    Band (cover T) l.rate l.pitch (l.zoom u x) ∧ x ≤ 2*Excess.factor T*mag (l.zoom u x) := by
  have f₀ : l.lag f u+l.lag u T=l.lag f T := by
    unfold Layer.lag
    ring
  have j : l.lag f u+x∈Icc M (l.lag f T) :=
    ⟨by linarith only [a,b.1,k,c],(add_le_add_right b.2 _).trans_eq f₀⟩
  have v := h _ j
  rw [translate_zoom] at v
  exact ⟨v.1,by linarith only [v.2,a,b.1,c]⟩

theorem ArcBand.bound (d : Radial.Selected P Y W y i f v σ q u)
    (p : 0<T) (h : T<endTime) :
    ∃ L>0, ∀ᶠ n in atTop, ∀ x∈Icc L ((endArc P e i n).lag (u n) T),
      let l := endArc P e i n
      Band (cover T) l.rate l.pitch (l.zoom (u n) x) ∧
        x ≤ 2*Excess.factor T*mag (l.zoom (u n) x) := by
  have a := ArcBand.extend d p h
  obtain ⟨_,j⟩ := budgets (M:=cover T) (by linarith only [a.pass.cover_large])
  obtain ⟨K,l,m⟩ := ArcBand.lag d
  obtain ⟨M,c,r⟩ := a.covered j d.last.sign
  refine ⟨2*(K+M),by positivity,?_⟩
  filter_upwards [r,m] with _ g b _ z
  exact shift_band l b z c g

end Cubic

end

/-! ## Exact relation of the cut arclength and the diameter chart -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile}
open Excess hiding shrink
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}
open Radial (run site)
open Excess.Winding (clock)
variable {u' r' : ℝ}
variable {d T : ℝ}
open Spiral.Frame
open Radial (family)
variable {M C H L : ℝ} {i : e^2=1}

def ratioAt (p : Profile) (r : ℝ) := shrink r/Excess.unit p

theorem ratio_pos (p : Profile) (j : 0≤r) : 0<ratioAt p r :=
  div_pos (Radial.shrink_pos j) (unit_pos p)

theorem tick_eq (p : Profile) (r u x : ℝ) :
    tick p r u x=u+(Excess.unit p^2)^2*(ratioAt p r*x) := by
  have a := unit_pos p
  have b := p.Ap
  have c := D_pos
  unfold tick ratioAt
  field_simp
  linear_combination -shrink r*x*unit_cancel p

theorem ratio_span (p : Profile) (i : e^2=1) (j : 0≤r) (u T : ℝ) :
    ratioAt p r*span p r u T=(chart p e i).lag u T := by
  have h := tick_span p j u T
  rw [tick_eq] at h
  change _=(T-u)/(Excess.unit p^2)^2
  rw [eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 (unit_pos p).ne'))]
  linarith only [h]

theorem Placed.sample (a : Placed l p y e (run p y e u) R) (x : ℝ) :
    l.curve x=rescale (ratioAt p (run p y e u))
      (Excess.sample p e (tick p (run p y e u) u x)) := by
  have j := unit_pos p
  rw [(a.reading x).value,Excess.sample,Radial.twice]
  congr 1
  rw [ratioAt];field_simp

theorem Placed.zoom (a : Placed l p y e (run p y e u) R) (x : ℝ) :
    l.curve x=rescale (ratioAt p (run p y e u))
      ((chart p e i).zoom u (ratioAt p (run p y e u)*x)) := by
  rw [a.sample,tick_eq];rfl

theorem Placed.rate (a : Placed l p y e r R) :
    l.drive=ratioAt p r^4*(chart p e i).rate := by
  have j := unit_pos p
  rw [a.drive,Passage.scale_time a.length]
  change _=(shrink r/Excess.unit p)^4*((Excess.unit p^2)^2*p.a)
  unfold Radial.shrink
  field_simp

theorem lengthSq_scale (d : ℝ) (v : Vector4) :
    lengthSq (rescale d v)=d^6*lengthSq v := by
  simp [lengthSq,rescale]
  ring

end Cubic

end

/-! ## Uniform transport of the stress and drive estimates under bounded dilation -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile}
open Excess hiding shrink
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}
open Radial (run site)
open Excess.Winding (clock)
variable {u' r' : ℝ}
variable {d T : ℝ}
open Spiral.Frame
open Radial (family)
variable {M C H L : ℝ} {i : e^2=1}

theorem transfer {m a g : ℝ} (h : 0<H) (i : 1/2≤d) (j : d≤2)
    (p : Band m a g v) (z : d*x≤2*H*mag v) :
    Band (64*m) (d^4*a) g (rescale d v) ∧ x≤16*H*mag (rescale d v) := by
  have q : 0<d := lt_of_lt_of_le (by norm_num) i
  have e := p.pos
  have k : d^6≤64 := (pow_le_pow_left₀ q.le j 6).trans_eq (by norm_num)
  refine ⟨⟨?_,p.pitch,?_,?_⟩,?_⟩
  · rw [mag_scale];positivity
  · rw [lengthSq_scale]
    have b : 0≤lengthSq v := by unfold lengthSq;positivity
    exact (mul_le_mul k p.sq b (by norm_num)).trans (by nlinarith only [sq_nonneg m])
  · rw [mag_scale,show d^4*a*(d^2*mag v)=d^6*(a*mag v) by ring,abs_mul,
      abs_of_pos (pow_pos q 6)]
    exact mul_le_mul k p.stress (abs_nonneg _) (by norm_num)
  rw [mag_scale]
  apply le_of_mul_le_mul_left _ q
  have b : 2≤16*d^3 := by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) i 3]
  linarith only [z,mul_le_mul_of_nonneg_right b (mul_pos h e).le]

structure Bounds (M H : ℝ) (l : Launch) (x : ℝ) : Prop where
  band : Band M l.drive (l.b/l.a) (l.curve x)
  linear : x≤H*mag (l.curve x)

theorem Placed.bounds (a : Placed l p y e (run p y e u) R) (i : e^2=1)
    (g : l.b/l.a=(chart p e i).pitch)
    (b : 0<L) (h : 0<Excess.factor T)
    (d : ratioAt p (run p y e u)∈Icc (1/2) 2)
    (z : ∀ t∈Icc L ((chart p e i).lag u T),
      Band (cover T) (chart p e i).rate (chart p e i).pitch ((chart p e i).zoom u t) ∧
      t≤2*Excess.factor T*mag ((chart p e i).zoom u t))
    (k : x∈Icc (2*L) (span p (run p y e u) u T)) :
    Bounds (64*cover T) (16*Excess.factor T) l x := by
  have j := ratio_pos p a.length
  have r := z (ratioAt p (run p y e u)*x) ⟨by
    linarith only [mul_le_mul d.1 k.1 (by positivity) j.le],
    (mul_le_mul_of_nonneg_left k.2 j.le).trans_eq (ratio_span p i a.length _ _)⟩
  have w := transfer h d.1 d.2 r.1 r.2
  rw [←a.zoom (i:=i),←a.rate (i:=i),←g] at w
  exact ⟨w.1,w.2⟩

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.ArcBand.lag
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.ArcBand.bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.ratio_span
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Placed.zoom
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Placed.rate
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Placed.bounds
