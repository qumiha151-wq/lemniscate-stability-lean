import SolitonClassification.NearMinimum.CenterMode

/-! # Physical decay, reversal and the central energy criterion for aligned legs -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Passage

namespace Center
variable {f g : Leg} {x s t a b C r L e : ℝ}

theorem growth (i : 0≤t) {m : ℕ} (n : m≤3) :
    scale t^m*tail t≤2000*χ t := by
  have l : scale t^m≤2*(1000+t) :=
    calc
      _ ≤ scale t^4 := pow_le_pow_right₀ (scale_one i) (by omega)
      _ = base t := four i
      _ ≤ _ := by unfold base;linarith
  have j : 2*(1000+t)*tail t=2000*χ t := by
    rw [tail,show χ t^3=χ t^2*χ t by ring,χ_sq i]
    have m : 0<1000+t := by positivity
    field_simp
    ring
  exact (mul_le_mul_of_nonneg_right l (tail_pos i).le).trans_eq j

theorem fades {z : ℝ → ℝ} {m : ℕ} (n : m≤3) (e : ∀ t≥0, |z t|≤tail t) :
    Tendsto (fun t => scale t^m*z t) atTop (𝓝 0) := by
  have b := χ_limit.const_mul 2000
  rw [mul_zero] at b
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ b
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t i
  rw [abs_mul,abs_of_pos (pow_pos (scale_pos i) m)]
  exact (mul_le_mul_of_nonneg_left (e _ i) (pow_pos (scale_pos i) m).le).trans (growth i n)

namespace Straight
variable (p : Straight f)
include p

theorem fading (j : Tendsto (angle f) atTop (𝓝 L)) : Core.Mode.Fades p.mode L := by
  have k := fades (by decide : 1≤3) p.k
  simp only [pow_one] at k
  exact ⟨j.comp time_top,k.comp time_top,
    (fades (by decide : 2≤3) p.v).comp time_top,(fades (by decide : 3≤3) p.F).comp time_top⟩

def Flat (f : Leg) := ∀ t≥0, f.k t=0 ∧ f.v t=0 ∧ f.F t=0

theorem flat (h : Core.Mode.Zero p.mode) : Flat f := by
  intro t i
  obtain ⟨_,a,b,c⟩ := h _ (length_nn i)
  simp only [mode,kArc,vArc,fArc,time_length i] at a b c
  have m := scale_pos i
  exact ⟨(mul_eq_zero.mp a).resolve_left m.ne',
    (mul_eq_zero.mp b).resolve_left (pow_pos m _).ne',
    (mul_eq_zero.mp c).resolve_left (pow_pos m _).ne'⟩

theorem glued (q : Straight g) (r : Reverse f g a) : Core.Mode.Glued p.mode q.mode := by
  constructor <;> simp [mode,kArc,vArc,fArc,r.first,r.last,r.slope,r.load]

theorem no_kernel (q : Straight g) (r : Reverse f g a)
    (u : Tendsto (angle f) atTop (𝓝 L)) (v : Tendsto (angle g) atTop (𝓝 L)) :
    L=0 ∧ Flat f ∧ Flat g := by
  obtain ⟨x,y,z⟩ := Core.Mode.no_kernel (p.glued q r) (by simp [mode])
    (p.fading u) (q.fading v)
  exact ⟨x,p.flat y,q.flat z⟩

end Straight
end Center
end Passage

end

/-! ## Reflection at the marked center and the common-angle test -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}

variable {w' z' : Family} {τ V L : ℝ}
def Matches (w w' : Family) :=
  ∀ᶠ n in atTop, ∃ c, Reverse (w.f n) (w'.f n) c

theorem Matches.sub (p : Matches w w') (i : Tendsto φ atTop atTop) :
    Matches (w.sub φ) (w'.sub φ) := i.eventually p

theorem Matches.jump (p : Matches w w') (r : Matches z z') (d : ℕ → ℝ) :
    ∀ᶠ n in atTop, ∃ c, Reverse (Compare.jump d w z n) (Compare.jump d w' z' n) c := by
  filter_upwards [p,r] with n m k
  obtain ⟨a,h⟩ := m
  obtain ⟨b,l⟩ := k
  refine ⟨(b-a)/d n,?_⟩
  constructor <;> simp only [Compare.jump,gap,mul_zero,h.first,h.last,h.slope,h.load,
    l.first,l.last,l.slope,l.load] <;> ring

structure Coupled (d R : ℕ → ℝ) (w z w' z' : Family) (σ τ q B U V K : ℝ) : Prop where
  plus : Aligned d R w z σ q B U K
  minus : Aligned d R w' z' τ q B V K
  one : Matches w w'
  two : Matches z z'

namespace Coupled
variable (p : Coupled d R w z w' z' σ τ q B U V K)
include p

theorem sub (i : Tendsto φ atTop atTop) :
    Coupled (d ∘ φ) (R ∘ φ) (w.sub φ) (z.sub φ) (w'.sub φ) (z'.sub φ) σ τ q B U V K :=
  ⟨p.plus.sub i,p.minus.sub i,p.one.sub i,p.two.sub i⟩

theorem extract :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X Y,
      Front (d ∘ φ) (w.sub φ) (z.sub φ) X ∧ Front (d ∘ φ) (w'.sub φ) (z'.sub φ) Y := by
  obtain ⟨j,h,X,_,b⟩ := p.plus.extract
  obtain ⟨k,i,Y,_,a⟩ := (p.minus.sub h.tendsto_atTop).extract
  exact ⟨_,h.comp i,X,Y,Windows.Limit.sub b.first i.tendsto_atTop,a.first⟩

theorem reverse (a : Front d w z X) (b : Front d w' z' Y) :
    Reverse (unpack X) (unpack Y) (X 0 0) := by
  have h := p.plus.front_at a le_rfl
  have k := p.minus.front_at b le_rfl
  have m := p.one.jump p.two d
  refine ⟨rfl,tendsto_nhds_unique (k.apply_nhds 0) ?_,
    tendsto_nhds_unique (h.apply_nhds 1) ?_,tendsto_nhds_unique (h.apply_nhds 2) ?_⟩
  · apply (h.apply_nhds 0).neg.congr'
    filter_upwards [m] with n y
    obtain ⟨_,r⟩ := y
    exact (congrArg Neg.neg r.first).trans r.last.symm
  · exact (k.apply_nhds 1).congr' (m.mono fun _ e => e.choose_spec.slope.symm)
  exact (k.apply_nhds 2).neg.congr' (m.mono fun _ e => e.choose_spec.load.symm)

theorem rigid (a : Front d w z X) (b : Front d w' z' Y)
    (u : Tendsto (Center.angle (unpack X)) atTop (𝓝 L))
    (v : Tendsto (Center.angle (unpack Y)) atTop (𝓝 L)) :
    L=0 ∧ Center.Straight.Flat (unpack X) ∧ Center.Straight.Flat (unpack Y) :=
  (p.plus.straight a).no_kernel (p.minus.straight b) (p.reverse a b) u v

end Coupled
end Compare
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Center.growth
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Center.Straight.fading
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Center.Straight.no_kernel
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Coupled.extract
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Coupled.reverse
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Coupled.rigid
