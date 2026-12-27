import LengthGrowth.LongChords.SpatialAverages

/-! # Integral limits with varying continuous spatial tests -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

namespace Average
variable {K B : ℝ} {F G : ℕ → ℝ → ℝ} {φ ψ : ℝ → ℝ}

open Material
structure Slow (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  ct : ∀ n,Continuous (F n)
  lim : Continuous f
  uniform : TendstoUniformlyOn F f atTop (Icc 0 1)

theorem Slow.read (a : Slow F f) (i : s∈Icc 0 1) {r₁ : ℕ → ℝ}
    (p : ∀ n,r₁ n∈Icc 0 1) (h : Tendsto r₁ atTop (𝓝 s))
    {j : ℕ → ℕ} (k : Tendsto j atTop atTop) :
    Tendsto (fun n => F (j n) (r₁ n)) atTop (𝓝 (f s)) :=
  (Evolution.Sequence.reindex k a.uniform).tendsto_comp (a.lim.continuousOn s i)
    (tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall p⟩)

theorem fixed (p : Continuous f) : Slow (fun _ => f) f :=
  ⟨fun _ => p,p,Metric.tendstoUniformlyOn_iff.mpr fun _ e =>
    Eventually.of_forall fun _ _ _ => by simpa only [dist_self]⟩
theorem number {a : ℕ → ℝ} (k : Tendsto a atTop (𝓝 b)) :
    Slow (fun n _ => a n) (fun _ => b) := by
  refine ⟨fun _ => continuous_const,continuous_const,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ i
  filter_upwards [Metric.tendsto_nhds.mp k δ i] with n h _ _
  exact (dist_comm _ _).trans_lt h
theorem Slow.mul (a : Slow F f) (b : Slow G g) :
    Slow (fun n x => F n x*G n x) (fun x => f x*g x) :=
  ⟨fun n => (a.ct n).mul (b.ct n),a.lim.mul b.lim,
    uniform_test (a.lim.mul b.lim).continuousOn (fun _ i _ p h _ k =>
      (a.read i p h k).mul (b.read i p h k))⟩
theorem Slow.add (a : Slow F f) (b : Slow G g) :
    Slow (fun n x => F n x+G n x) (fun x => f x+g x) :=
  ⟨fun n => (a.ct n).add (b.ct n),a.lim.add b.lim,a.uniform.add b.uniform⟩
theorem Slow.sub (a : Slow F f) (b : Slow G g) :
    Slow (fun n x => F n x-G n x) (fun x => f x-g x) :=
  ⟨fun n => (a.ct n).sub (b.ct n),a.lim.sub b.lim,a.uniform.sub b.uniform⟩
theorem Slow.div (a : Slow F f) (b : Slow G g) (m : ∀ n x,G n x≠0) (l : ∀ x,g x≠0) :
    Slow (fun n x => F n x/G n x) (fun x => f x/g x) :=
  ⟨fun n => (a.ct n).div (b.ct n) (m n),a.lim.div b.lim l,
    uniform_test (a.lim.div b.lim l).continuousOn (fun x i _ p h _ k =>
      (a.read i p h k).div (b.read i p h k) (l x))⟩

theorem Slow.pow (a : Slow F f) (d : ℕ) :
    Slow (fun n x => F n x^d) (fun x => f x^d) :=
  ⟨fun n => (a.ct n).pow d,a.lim.pow d,
    uniform_test (a.lim.pow d).continuousOn (fun _ i _ p h _ k =>
      (a.read i p h k).pow d)⟩
theorem Slow.sqrt (a : Slow F f) :
    Slow (fun n x => √(F n x)) (fun x => √(f x)) :=
  ⟨fun n => (a.ct n).sqrt,a.lim.sqrt,uniform_test a.lim.sqrt.continuousOn
    (fun _ i _ p h _ k => (a.read i p h k).sqrt)⟩
end Average
end Recovery

end

/-! ## Integral laws with moving spatial tests -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

namespace Average
variable {K B : ℝ} {F G : ℕ → ℝ → ℝ} {φ ψ : ℝ → ℝ}

structure Law (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  ct : ∀ n,Continuous (F n)
  lim : Continuous f
  test : ∀ {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ},Slow G g →
    Tendsto (fun n => pair (G n) (F n)) atTop (𝓝 (pair g f))

theorem Slow.law (a : Slow F f) : Law F f := by
  refine ⟨a.ct,a.lim,?_⟩
  intro G g l
  have t := l.mul a
  exact Material.prim_limit t.ct t.lim t.uniform (right_mem_Icc.mpr zero_le_one)

theorem of_prim (a : ∀ n,Continuous (F n)) (k : ∀ n,norm₁ (F n)≤K)
    {e : ℕ → ℝ} (u : Tendsto e atTop (𝓝 0))
    (h : ∀ n,∀ x∈Icc (0:ℝ) 1,|prim (F n) x|≤e n) :
    Law F (fun _ => 0) := by
  refine ⟨a,continuous_const,?_⟩
  intro G g l
  have d := (norm₁_nonneg (F 0)).trans (k 0)
  rw [show pair g (fun _ => 0)=0 by simp [pair]]
  apply Metric.tendsto_nhds.mpr
  intro ε i
  let δ := ε/(2*(K+1))
  have b : 0<δ := by unfold δ;positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp l.uniform _ b,
    Metric.tendsto_nhds.mp (pair_sqz a k u h l.lim) _ (half_pos i)] with n p q
  have v := pair_dist (l.ct n) l.lim (a n) (B:=δ) (fun x j => by
    rw [←Real.dist_eq,dist_comm];exact (p _ j).le)
  have m := mul_le_mul_of_nonneg_left (k n) b.le
  have w : δ*(2*(K+1))=ε := div_mul_cancel₀ _ (by positivity)
  apply (dist_triangle _ _ _).trans_lt
  exact add_lt_add_of_le_of_lt (v.trans (m.trans (by linarith only [b,w] : δ*K≤ε/2))) q |>.trans_eq
    (add_halves ε)

theorem Law.mul (a : Law F f) (b : Slow G g) :
    Law (fun n x => G n x*F n x) (fun x => g x*f x) := by
  refine ⟨fun n => (b.ct n).mul (a.ct n),b.lim.mul a.lim,?_⟩
  intro H k h
  simpa only [pair,mul_assoc] using a.test (h.mul b)

theorem Law.congr (a : Law F f) (b : ∀ n x,F n x=G n x) (j : ∀ x,f x=g x) : Law G g :=
  (show F=G by exact funext (fun n => funext (b n))) ▸ ((show f=g by exact funext j) ▸ a)

theorem pair_add (p : Continuous φ) (a : Continuous f) (b : Continuous g) :
    pair φ (fun x => f x+g x)=pair φ f + pair φ g := by
  simp only [pair,mul_add]
  exact intervalIntegral.integral_add ((p.mul a).intervalIntegrable _ _) ((p.mul b).intervalIntegrable _ _)

theorem Law.add (a : Law F f) (b : Law G g) :
    Law (fun n x => F n x+G n x) (fun x => f x+g x) := by
  refine ⟨fun n => (a.ct n).add (b.ct n),a.lim.add b.lim,?_⟩
  intro H k h
  simp only [pair_add h.lim a.lim b.lim,pair_add (h.ct _) (a.ct _) (b.ct _)]
  exact (a.test h).add (b.test h)

theorem Law.sub (a : Law F f) (b : Law G g) :
    Law (fun n x => F n x-G n x) (fun x => f x-g x) :=
  (a.add (b.mul (fixed (continuous_const (y:=(-1:ℝ)))))).congr
    (fun _ _ => by ring) (fun _ => by ring)
end Average
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Average.Slow.read
#print axioms LengthGrowth.LongChords.Recovery.Average.fixed
#print axioms LengthGrowth.LongChords.Recovery.Average.number
#print axioms LengthGrowth.LongChords.Recovery.Average.Slow.mul
#print axioms LengthGrowth.LongChords.Recovery.Average.Slow.add
#print axioms LengthGrowth.LongChords.Recovery.Average.Slow.sub
#print axioms LengthGrowth.LongChords.Recovery.Average.Slow.div
#print axioms LengthGrowth.LongChords.Recovery.Average.Slow.pow
#print axioms LengthGrowth.LongChords.Recovery.Average.Slow.sqrt
#print axioms LengthGrowth.LongChords.Recovery.Average.of_prim
#print axioms LengthGrowth.LongChords.Recovery.Average.Slow.law
#print axioms LengthGrowth.LongChords.Recovery.Average.Law.mul
#print axioms LengthGrowth.LongChords.Recovery.Average.Law.congr
#print axioms LengthGrowth.LongChords.Recovery.Average.pair_add
#print axioms LengthGrowth.LongChords.Recovery.Average.Law.add
#print axioms LengthGrowth.LongChords.Recovery.Average.Law.sub
