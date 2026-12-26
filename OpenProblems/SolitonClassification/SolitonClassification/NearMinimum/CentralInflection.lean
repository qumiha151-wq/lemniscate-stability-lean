import SolitonClassification.NearMinimum.EvenWaveCount

/-! # The central zero is the only one left outside the rotating wave -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}

structure PassageAt (p : Profile) (R : ℝ) : Prop where
  pos : 0<R
  start : p.c.k 0=0
  prior : ∀ s∈Ioc 0 R, p.c.k s≠0
  mirror : ∀ s, p.c.k (p.c.period-s)= -p.c.k s

theorem PassageAt.whole (g : PassageAt p R) (i : s∈Ioc 0 R) (j : t∈Ioc 0 R) :
    roots p=insert 0 (betweenCuts p s t) := by
  ext x
  constructor
  · rintro ⟨⟨m,l⟩,e⟩
    rcases m.eq_or_lt with rfl|m
    · exact mem_insert _ _
    refine mem_insert_of_mem _ ⟨⟨lt_of_not_ge (fun u => g.prior x ⟨m,u.trans i.2⟩ e),
      lt_of_not_ge ?_⟩,e⟩
    intro z
    apply g.prior (p.c.period-x) ⟨sub_pos.mpr l,by linarith only [z,j.2]⟩
    rw [g.mirror,show p.c.k x=0 from e,neg_zero]
  intro l
  rcases mem_insert_iff.mp l with rfl|⟨⟨v,w⟩,e⟩
  · exact ⟨⟨le_rfl,p.c.period_pos⟩,g.start⟩
  exact ⟨⟨i.1.le.trans v.le,by linarith only [j.1,w]⟩,e⟩

theorem PassageAt.label (g : PassageAt p R) (h : Pinned p x) (u j : ℝ)
    (i : run p x 1 u∈Ioc 0 R) (l : run p x (-1) j∈Ioc 0 R) (a : Count p n) :
    number p u j+1=n := by
  rw [count_at_origin h,←a.exact_count,g.whole i l]
  have f := a.finite
  rw [g.whole i l,finite_insert] at f
  exact (ncard_insert_of_notMem (fun k => i.1.not_ge k.1.1.le) f).symm

end Radial

end

/-! ## Locate the first cuts before the two prescribed shooting sections -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}

structure ExitAt (p : Profile) (M q : ℝ) : Prop where
  low : p.orbit.G 0=0 ∧ ‖p.X 0‖≤M ∧ Radius.stress p.c 0≤M
  found : ∃ R, PassageAt p R ∧ ∀ x, Pinned p x → ∀ e : ℝ, e^2=1 →
    q≤|coord (scaled p x e R)|

theorem Sheet.total_count (d : Sheet P y u j σ τ q N) {m : ℕ → ℕ}
    (h : ∀ᶠ i in atTop, ExitAt (P i) M q)
    (c : ∀ᶠ i in atTop, Count (P i) (m i)) :
    ∀ᶠ i in atTop, N i+1=m i := by
  obtain ⟨_,_,_,_,_,_,v⟩ := d.cut
  have a := pinned v.left.center (h.mono fun _ b => b.low)
  filter_upwards [d.count,a,h,c,v.left.cut,v.right.cut] with i l b f w k t
  obtain ⟨R,g,r⟩ := f.found
  rw [←l]
  exact g.label b (u i) (j i) ⟨k.pos,earlier_cut k g.pos.le (r _ b _ (by norm_num))⟩
    ⟨t.pos,earlier_cut t g.pos.le (r _ b _ (by norm_num))⟩ w

end Radial

end

/-! ## The normalized rotating profile has a simple central zero and no earlier zeros -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
open RadialTurns
namespace Rotor
variable {L A K : ℝ} {n : ℕ}
variable (h : Trip L A q K a b n)

variable (d : Scale) (u : d.Valid h.profile)

theorem passage (o : Outgoing h.arc) :
    PassageAt (d.image h.profile u) (h.arc.R^3/d.t) := by
  refine ⟨div_pos (pow_pos h.arc.pos _) d.pos,?_,?_,?_⟩
  · rw [d.k_zero,mul_zero]
    exact h.half.start.inflection
  · intro s i k
    rw [d.k_zero] at k
    apply (o.positive (d.t*s) ⟨mul_pos d.pos i.1,?_⟩).ne' k
    rw [mul_comm]
    exact (le_div_iff₀ d.pos).mp i.2
  intro s
  change d.σ*d.t*h.arc.x.k (d.t*(h.profile.c.period/d.t-s))= -(d.σ*d.t*h.arc.x.k (d.t*s))
  rw [mul_sub,mul_div_cancel₀ _ d.nz,h.period,h.reflect_k,mul_neg]

theorem center_X : (d.image h.profile u).X 0=0 := by
  rw [d.position,mul_zero,h.position]
  have k := h.half.start
  simp [vec,k.normal,k.tangent,Scale.act]

theorem low (a : d.t≤2) : (d.image h.profile u).orbit.G 0=0 ∧
    ‖(d.image h.profile u).X 0‖≤4*A ∧ Radius.stress (d.image h.profile u).c 0≤4*A := by
  let p := d.image h.profile u
  have i : p.X 0=0 := center_X h d u
  have e : loadVector (NearMinimum.jet p 0)=0 := by rw [physical_load,i,mul_zero,zero_mul]
  have x := h.arc.box.cap
  have r := d.pos
  refine ⟨?_,by rw [i,norm_zero];positivity,?_⟩
  · have w := congrArg Complex.re e
    simpa [loadVector,jet_eq] using w
  change Radius.stress (d.curve h.profile) 0≤_
  rw [d.stress,mul_zero]
  exact (mul_le_mul_of_nonneg_left (Excess.Departure.center_low h) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [pow_le_pow_left₀ r.le a 2]) x.le)

end Rotor
end Radial

end

/-! ## Both normalized sections have the same signed shooting coordinate -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
open RadialTurns
namespace Rotor
variable {L A K : ℝ} {n : ℕ}
variable (h : Trip L A q K a b n)
variable (d : Scale) (u : d.Valid h.profile)

theorem force (s : ℝ) :
    (d.image h.profile u).orbit.F s = d.σ*d.t^3*Spiral.F h.arc.x (d.t*s) := by
  have l := d.force h.profile s
  rw [Profile.orbit_force]
  change (d.curve h.profile).force s=_
  rw [←ClosedUnitFrenetCurve.positionForce_eq,l]
  rw [show h.profile.c=h.half.curve by rfl,h.half.law,
    (h.half.supports _).1,(h.half.supports _).2]
  rfl

def zeta (d : Scale) (r : ℝ) := d.t*r*shrink (r^3/d.t)

def readout (d : Scale) (w : Arc L A q K) :=
  let J := Spiral.jet w.x w.R
  zeta d w.R*J.a+zeta d w.R^2*J.b+zeta d w.R^3*J.c

theorem tip_forward (f : Pinned (d.image h.profile u) x) :
    coord (scaled (d.image h.profile u) x 1 (h.arc.R^3/d.t))=d.σ*readout d h.arc := by
  rw [scaled,base,f,jet_eq,force,one_mul,one_mul,mul_div_cancel₀ _ d.nz]
  let s := h.arc.R^3/d.t
  change shrink s * (d.σ*d.t*h.arc.x.k (d.t*s))+
    shrink s^2 * (d.σ*d.t^2*h.arc.x.v (d.t*s))-
    shrink s^3 * (-(d.σ*d.t^3*Spiral.F h.arc.x (h.arc.R^3)))=_
  rw [show d.t*s=h.arc.R^3 from mul_div_cancel₀ _ d.nz]
  have r := h.arc.pos
  unfold readout zeta
  simp only [Spiral.jet,s]
  field_simp
  ring

theorem tip_backward (f : Pinned (d.image h.profile u) x) :
    coord (scaled (d.image h.profile u) x (-1) (h.arc.R^3/d.t))=d.σ*readout d h.arc := by
  rw [←tip_forward h d u f,scaled,scaled,base,base,f,f,jet_eq,jet_eq,force,force]
  let s := h.arc.R^3/d.t
  have w := h.half.start.symmetry (d.t*s)
  simp only [mul_zero,zero_sub] at w
  change (-1*shrink s) * (d.σ*d.t*h.arc.x.k (d.t*(-1*s)))+
    (-1*shrink s)^2 * (d.σ*d.t^2*h.arc.x.v (d.t*(-1*s)))-
    (-1*shrink s)^3 * (-(d.σ*d.t^3*Spiral.F h.arc.x (d.t*(-1*s))))=
    (1*shrink s) * (d.σ*d.t*h.arc.x.k (d.t*(1*s)))+
    (1*shrink s)^2 * (d.σ*d.t^2*h.arc.x.v (d.t*(1*s)))-
    (1*shrink s)^3 * (-(d.σ*d.t^3*Spiral.F h.arc.x (d.t*(1*s))))
  simp only [one_mul,neg_one_mul,mul_neg,Spiral.F,w.1,w.2.1,w.2.2.1,w.2.2.2]
  ring

end Rotor
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.PassageAt.label
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Sheet.total_count
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Rotor.passage
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Rotor.low
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Rotor.tip_forward
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Rotor.tip_backward
