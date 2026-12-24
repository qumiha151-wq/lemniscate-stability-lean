import SolitonClassification.Excess.FrozenDeparture
import SolitonClassification.Ray.PhaseMass

/-! # Uniform neighborhood and interior estimates in the two time scales -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

variable {A B u y : ℕ → ℝ} {w : ℕ → ℝ → Vector4}

variable {φ : ℕ → ℕ} {ε : ℝ}

variable {S : ℝ} {f : ℕ → ℝ}

variable {Z : ℕ → Layer} {d : Layer}

open Ray (waveHeight endTime)
variable {T M C H : ℝ}

theorem on_intervals {P : ℕ → ℝ → Prop} (i : Tendsto A atTop (𝓝 a))
    (j : Tendsto B atTop (𝓝 b))
    (h : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ t ∈ Icc a b, ∀ y : ℕ → ℝ,
      (∀ n, y n ∈ Icc (A (φ n)) (B (φ n))) →
      Tendsto y atTop (𝓝 t) → ∀ᶠ n in atTop, P (φ n) (y n)) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (A n) (B n), P n t := by
  by_contra k
  rw [not_eventually] at k
  push Not at k
  obtain ⟨φ,u,v⟩ := frequently_iff_seq_forall.mp (k.and_eventually
    ((i.eventually_const_lt (show a-1<a by linarith)).and
      (j.eventually_lt_const (show b<b+1 by linarith))))
  choose y m r using fun n => (v n).1
  have w (n) : y n ∈ Icc (a-1) (b+1) :=
    ⟨(v n).2.1.le.trans (m n).1,(m n).2.trans (v n).2.2.le⟩
  obtain ⟨t,_,ψ,l,q⟩ := isCompact_Icc.tendsto_subseq w
  have f := u.comp l.tendsto_atTop
  have g : t ∈ Icc a b :=
    ⟨le_of_tendsto_of_tendsto' (i.comp f) q (fun n => (m (ψ n)).1),
     le_of_tendsto_of_tendsto' q (j.comp f) (fun n => (m (ψ n)).2)⟩
  obtain ⟨n,bn⟩ := (h _ f t g _ (fun n => m (ψ n)) q).exists
  exact r (ψ n) bn

def cover (T : ℝ) := 4+T
def factor (T : ℝ) := 48*cover T+6/(2-γ*T)

/-- The normal and tangential load components need not converge separately
on the oscillating part. Their squared norm and the stress suffice. -/
structure Passage (Z : ℕ → Layer) (S T : ℝ) : Prop extends Front Z S where
  time : 0<T
  interior : T<endTime
  load : ∀ t ∈ Icc 0 T,
    Tendsto (fun n => lengthSq ((Z n.1).z n.2)) (focus t) (𝓝 ((1-γ*t)^2))
  weight : ∀ t ∈ Icc 0 T,
    Tendsto (fun n => (Z n.1).weight n.2) (focus t) (𝓝 (waveHeight t))

namespace Passage
variable (g : Passage Z S T)
include g

theorem sub (i : Tendsto φ atTop atTop) : Passage (Z ∘ φ) S T :=
  by
    refine ⟨g.toFront.sub i,g.time,g.interior,?_,?_⟩
    · intro t j
      have a := (g.load t j).comp ((i.comp tendsto_fst).prodMk tendsto_snd)
      simp only [Function.comp_def] at a ⊢
      exact a
    · intro t j
      have a := (g.weight t j).comp ((i.comp tendsto_fst).prodMk tendsto_snd)
      simp only [Function.comp_def] at a ⊢
      exact a

theorem cover_large : 4<cover T := by unfold cover; exact lt_add_of_pos_right _ g.time

theorem end_gap : 0<2-γ*T := by
  have a := (lt_div_iff₀ γ_pos).mp g.interior
  linarith

theorem factor_big : 48*cover T<factor T :=
  lt_add_of_pos_right _ (div_pos (by norm_num) g.end_gap)

theorem factor_pos : 0<factor T := lt_trans (by linarith only [g.cover_large]) g.factor_big

theorem weight_gap (i : t ∈ Ioc 0 T) : t<factor T*waveHeight t := by
  have a := Ray.height_pos (show t ∈ Ioo 0 endTime from ⟨i.1,i.2.trans_lt g.interior⟩)
  have q : 6/(2-γ*T)<factor T := lt_add_of_pos_left _ (by linarith only [g.cover_large])
  apply lt_trans _ (mul_lt_mul_of_pos_right q a)
  rw [div_mul_eq_mul_div,lt_div_iff₀ g.end_gap,waveHeight]
  linarith only [mul_le_mul_of_nonneg_left i.2 (mul_nonneg γ_pos.le i.1.le),mul_pos i.1 g.end_gap]

end Passage

end

/-! ## Passing between the slow and the fast times -/

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

variable {A B u y : ℕ → ℝ} {w : ℕ → ℝ → Vector4}

variable {φ : ℕ → ℕ} {ε : ℝ}

variable {S : ℝ} {f : ℕ → ℝ}

variable {Z : ℕ → Layer} {d : Layer}

open Ray (waveHeight endTime)
variable {T M C H : ℝ}

namespace Layer
variable (l : Layer)

def rate := l.d^2*l.a
def pitch := l.b/l.a
def lag (s t : ℝ) := (t-s)/l.d^2

theorem pos_sq : 0<l.d^2 := sq_pos_of_pos l.dp
theorem exact_time (s t : ℝ) : s+l.d^2*l.lag s t=t := by
  unfold lag
  rw [mul_div_cancel₀ _ l.pos_sq.ne',add_sub_cancel]

@[simp] theorem zoom_lag (s t : ℝ) : l.zoom s (l.lag s t)=l.z t := by
  rw [zoom,l.exact_time]

theorem lag_time (s t : ℝ) : l.lag s (s+l.d^2*t)=t := by
  rw [lag,add_sub_cancel_left,mul_div_cancel_left₀ _ l.pos_sq.ne']

theorem pitch_eq (h : l.a≠0) : l.rate*l.pitch=l.d^2*l.b := by
  unfold rate pitch
  rw [mul_assoc,mul_div_cancel₀ _ h]

theorem flow (h : l.a≠0) (s : ℝ) :
    Solves (driven l.rate (l.rate*l.pitch)) (l.zoom s) := by
  rw [l.pitch_eq h]
  exact l.ode s

theorem strength (t : ℝ) : l.rate*mag (l.z t)=l.a*l.weight t := by
  unfold rate weight
  ring

end Layer

namespace Front
variable (e : Front Z S)
include e

theorem speed : Tendsto (fun n => (Z n).pitch) atTop (𝓝 0) := by
  simpa only [zero_div,Pi.div_def,Layer.pitch] using e.vanishes.div e.dilation one_ne_zero

theorem small_pitch : ∀ᶠ n in atTop, (Z n).a≠0 ∧ |(Z n).pitch|≤1 := by
  have v := e.speed.abs
  rw [abs_zero] at v
  filter_upwards [e.dilation.eventually_const_lt zero_lt_one,v.eventually_lt_const zero_lt_one]
    with n a b
  exact ⟨a.ne',b.le⟩

theorem lag_infinite (i : Tendsto f atTop (𝓝 0)) (j : 0<t) :
    Tendsto (fun n => (Z n).lag (f n) t) atTop atTop := by
  have k := e.scale.pow 2
  rw [zero_pow (by decide : 2≠0)] at k
  have h := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨k,Eventually.of_forall (fun n => (Z n).pos_sq)⟩)
  have q := i.const_sub t
  rw [sub_zero] at q
  simpa only [Layer.lag,div_eq_mul_inv,Function.comp_def] using q.pos_mul_atTop j h

end Front

namespace Marked
variable (e : Marked Z S f p)
include e

theorem early (s : ℝ) : Tendsto (fun n => f n+(Z n).d^2*s) atTop (𝓝 0) := by
  simpa using e.center.add ((e.scale.pow 2).mul_const s)

end Marked

end

/-! ## Away from the junction the slow profile gives the required uniform estimates -/

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

variable {A B u y : ℕ → ℝ} {w : ℕ → ℝ → Vector4}

variable {φ : ℕ → ℕ} {ε : ℝ}

variable {S : ℝ} {f : ℕ → ℝ}

variable {Z : ℕ → Layer} {d : Layer}

open Ray (waveHeight endTime)
variable {T M C H : ℝ}

namespace Passage
variable (g : Passage Z S T)
include g

theorem strength (h : t ∈ Icc 0 T) (i : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => |(Z n).rate*mag ((Z n).z (y n))|) atTop (𝓝 (waveHeight t)) := by
  have a := (g.dilation.mul ((g.weight _ h).comp (tendsto_id.prodMk i))).abs
  rw [one_mul,abs_of_nonneg (Ray.height_nn ⟨h.1,h.2.trans g.interior.le⟩)] at a
  exact a.congr fun n => congrArg abs ((Z n).strength _).symm

theorem zone (i : Tendsto y atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Zone (cover T) (Z n).rate (Z n).pitch ((Z n).z (y n)) := by
  have u := ((g.load 0 ⟨le_rfl,g.time.le⟩).comp (tendsto_id.prodMk i))
  have m := g.strength ⟨le_rfl,g.time.le⟩ i
  rw [mul_zero,sub_zero,one_pow] at u
  rw [show waveHeight 0=0 by unfold waveHeight;ring] at m
  have w : 1<cover T^2 := one_lt_pow₀ (by linarith only [g.cover_large]) (by decide)
  filter_upwards [g.small_pitch,u.eventually_lt_const w,
    u.eventually_const_lt (by norm_num : (1:ℝ)/4<1),
    m.eventually_lt_const (by norm_num : (0:ℝ)<1/100)] with n j a b r
  exact ⟨j.2,a.le,b.le,r.le⟩

theorem middle (h : t ∈ Ioc 0 T) (i : Tendsto y atTop (𝓝 t))
    (j : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Band (cover T) (Z n).rate (Z n).pitch ((Z n).z (y n)) ∧
      (Z n).lag (f n) (y n) ≤ factor T * mag ((Z n).z (y n)) := by
  have u := Ioc_subset_Icc_self h
  have m := (g.load t u).comp (tendsto_id.prodMk i)
  have w := (g.weight t u).comp (tendsto_id.prodMk i)
  have a : 0<waveHeight t := Ray.height_pos ⟨h.1,h.2.trans_lt g.interior⟩
  have k : waveHeight t<cover T := by
    unfold cover waveHeight
    linarith only [h.1,h.2,mul_nonneg γ_pos.le (sq_nonneg t)]
  have r : (1-γ*t)^2<cover T^2 := by
    have a := g.cover_large
    apply (sq_lt_sq₀ (by positivity : 0 ≤ |1-γ*t|) (by linarith only [a] : 0≤cover T)).mpr
        (abs_lt.mpr ⟨by linarith only [a,g.end_gap,mul_le_mul_of_nonneg_left h.2 γ_pos.le],
          by linarith only [a,mul_pos γ_pos h.1]⟩) |>.trans_eq' (sq_abs _)
  have l := i.sub j
  rw [sub_zero] at l
  filter_upwards [g.small_pitch,w.eventually_const_lt a,m.eventually_lt_const r,
    (g.strength u i).eventually_lt_const k,
    l.eventually_lt (w.const_mul (factor T)) (g.weight_gap h)] with n q v x b d
  have z := (Z n).pos_sq
  have b₀ : 0 < mag ((Z n).z (y n)) :=
    pos_of_mul_pos_right v z.le
  refine ⟨⟨b₀,q.2,x.le,b.le⟩,?_⟩
  rw [Layer.lag,div_le_iff₀ z]
  exact d.le.trans_eq (by simp only [Function.comp_apply,id_eq,Layer.weight]; ring)

end Passage

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.on_intervals
#print axioms ClosedSimilarity.Limits.Excess.Passage.weight_gap
#print axioms ClosedSimilarity.Limits.Excess.Layer.flow
#print axioms ClosedSimilarity.Limits.Excess.Front.lag_infinite
#print axioms ClosedSimilarity.Limits.Excess.Passage.zone
#print axioms ClosedSimilarity.Limits.Excess.Passage.middle
