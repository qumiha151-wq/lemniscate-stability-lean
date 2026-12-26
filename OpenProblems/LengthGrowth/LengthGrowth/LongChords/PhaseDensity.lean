import LengthGrowth.LongChords.PhaseContact

/-! # Time independence of the normalized density -/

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
namespace Similarity

namespace Slice
variable {S : Frame} {U V : Slice S}

theorem rigid (u : U.Positive) (v : V.Admissible) (n : ∀ s, 0≤V.F s) (hit : V.F a=0) :
    ∀ s, V.F s=0 := by
  by_cases ab : V.A=0 ∧ V.B=0
  · intro s
    exact (mul_eq_zero.mp (show S.κ s*V.F s=0 by
      simpa only [ab.1,ab.2,zero_mul,add_zero] using V.normal s)).resolve_left (S.curved s)
  have nz : V.A≠0 ∨ V.B≠0 := by tauto
  have nh (s) (z : V.F s=0) : V.A*S.h s+V.B*S.g s=0 := by
    simpa only [z,mul_zero,zero_add] using V.normal s
  have ds (s) (z : V.F s=0) : deriv V.F s=0 := by
    have m : IsLocalMin V.F s := Eventually.of_forall (fun y => z.le.trans (n y))
    exact m.hasDerivAt_eq_zero (V.df s).hasDerivAt
  obtain ⟨p,q,w⟩ := v
  have h : p*S.h a+q*S.g a=0 := by
    rw [←w,weight,hit,ds a hit]
    ring
  obtain ⟨j,hp,hq⟩ := spanning nz (dependent (u.regular a) (nh a hit) h)
  refine contact (k:=-j) S.pos V.pf V.pc (fun s => (V.df s).hasDerivAt)
    (fun s => (V.dc s).hasDerivAt) n hit (fun s => ?_) (fun s z y => ?_)
  · apply mul_left_cancel₀ (S.curved s)
    change S.κ s*V.weight s=_
    rw [w s,hp,hq]
    linear_combination j*V.normal s
  have l : -V.B*S.h s+V.A*S.g s=0 := by
    have m := V.tangent s
    rw [ds s z,y] at m
    linarith only [m]
  have d := dependent (u.regular s) (nh s z) l
  exact ab ⟨by nlinarith only [d,sq_nonneg V.B],by nlinarith only [d,sq_nonneg V.A]⟩

theorem proportional (u : U.Positive) (v : V.Positive)
    (all : ∀ a b, (U.mix V a b).Admissible) :
    ∃ m : ℝ, 0<m ∧ ∀ s, U.F s=m*V.F s := by
  obtain ⟨a,b⟩ := peak S.pos (show Function.Periodic (fun s => -(U.F s/V.F s)) S.L
    from fun s => by simp only [U.pf s,V.pf s])
    (U.df.continuous.div V.df.continuous (fun s => (v s).ne')).neg
  let m := U.F a/V.F a
  have z (s) : 0≤(U.mix V 1 (-m)).F s := by
    change 0≤1*U.F s+-m*V.F s
    linarith only [(le_div_iff₀ (v s)).mp (neg_le_neg_iff.mp (b s))]
  have h : (U.mix V 1 (-m)).F a=0 := by
    change 1*U.F a+-m*V.F a=0
    unfold m
    rw [neg_mul,div_mul_cancel₀ _ (v a).ne']
    ring
  refine ⟨m,div_pos (u _) (v _),fun s => ?_⟩
  have i := rigid u (all _ _) z h s
  change 1*U.F s+-m*V.F s=0 at i
  linarith only [i]
end Slice
end Similarity

end

/-! ## Normalizing at one point puts the speed coefficients on an affine line -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

namespace Slice
variable {S : Frame} {U V : Slice S}

def normed (U : Slice S) := U.mix U (1/U.F 0) 0
theorem nf (s : ℝ) : U.normed.F s=U.F s/U.F 0 := by
  simp only [normed,mix,zero_mul,add_zero,one_div,inv_mul_eq_div]
theorem Positive.unit (p : U.Positive) : U.normed.F 0=1 := by rw [nf,div_self (p _).ne']
theorem Positive.normed (p : U.Positive) : U.normed.Positive := fun s => by
  rw [nf];exact div_pos (p s) (p 0)

theorem equal_middle {θ : ℝ → Slice S} {J : Set ℝ}
    (c : IsPreconnected J) (x : a∈J) (y : b∈J)
    (pos : ∀ t∈J, (θ t).Positive) (one : ∀ t∈J, (θ t).F 0=1)
    (ia : ContinuousOn (fun t => (θ t).A) J) (ib : ContinuousOn (fun t => (θ t).B) J) :
    ∃ t∈J, θ t=(θ a).mix (θ b) (1/2) (1/2) := by
  let W := (θ a).mix (θ b) (1/2) (1/2)
  have w : W.F 0=1 := by
    simp only [W,mix,one a x,one b y];norm_num
  have h (t) (j : t∈J) : ((θ t).A-W.A)*S.h 0+((θ t).B-W.B)*S.g 0=0 := by
    have v := (θ t).normal 0
    have u := W.normal 0
    rw [one t j] at v
    rw [w] at u
    linear_combination v-u
  have mid {f : ℝ → ℝ} (d : ContinuousOn f J) : ∃ t∈J, f t=1/2*f a+1/2*f b := by
    rcases le_total (f a) (f b) with k|k
    · exact c.intermediate_value₂ x y d continuousOn_const (by linarith) (by linarith)
    exact c.intermediate_value₂ y x d continuousOn_const (by linarith) (by linarith)
  rcases (pos a x).regular 0 with j|j
  · obtain ⟨t,d,v⟩ := mid ib
    have u : (θ t).B=W.B := v
    refine ⟨t,d,determined _ _ ?_ u⟩
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show ((θ t).A-W.A)*S.h 0=0 by
      simpa only [u,sub_self,zero_mul,add_zero] using h t d)).resolve_right j)
  obtain ⟨t,d,v⟩ := mid ia
  have u : (θ t).A=W.A := v
  refine ⟨t,d,determined _ _ u ?_⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show ((θ t).B-W.B)*S.g 0=0 by
    simpa only [u,sub_self,zero_mul,zero_add] using h t d)).resolve_right j)
end Slice
end Similarity

end

/-! ## A continuous family of admissible positive slices has fixed density ratios -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

namespace Slice
variable {S : Frame} {θ : ℝ → Slice S} {J : Set ℝ}

theorem density_ratio (c : IsPreconnected J) (x : a∈J) (y : b∈J)
    (pos : ∀ t∈J, (θ t).Positive)
    (adm : ∀ t∈J, (θ t).Admissible)
    (ia : ContinuousOn (fun t => (θ t).A) J) (ib : ContinuousOn (fun t => (θ t).B) J)
    (i0 : ContinuousOn (fun t => (θ t).F 0) J) (s : ℝ) :
    (θ a).F s/(θ a).F 0=(θ b).F s/(θ b).F 0 := by
  let P (t) := (θ t).normed
  have ad (t) (d : t∈J) : (P t).Admissible := (adm t d).scale _
  have np (t) (d : t∈J) : (P t).Positive := (pos t d).normed
  have u (t) (d : t∈J) : (P t).F 0=1 := (pos t d).unit
  have h := continuousOn_const (c:=(1:ℝ)) |>.div i0 (fun t d => (pos t d 0).ne')
  obtain ⟨t,d,m⟩ := equal_middle c x y np u
    ((h.mul ia).add (continuousOn_const.mul ia)) ((h.mul ib).add (continuousOn_const.mul ib))
  have r := ad t d
  rw [m] at r
  obtain ⟨l,_,z⟩ := proportional (np a x) (np b y)
    ((ad a x).interpolate (ad b y) r)
  have o : l=1 := by simpa only [u a x,u b y,mul_one,eq_comm] using z 0
  rw [←nf,←nf]
  exact (z s).trans (by rw [o,one_mul])

theorem fixed_density {ν : ℝ → ℝ → ℝ}
    (c : IsPreconnected J) (x : a∈J) (y : b∈J)
    (pos : ∀ t∈J, ∀ s, 0<ν t s) (n : ∀ t∈J, Continuous (ν t))
    (square : ∀ t∈J, ∀ s, (θ t).F s=ν t s^2)
    (adm : ∀ t∈J, (θ t).Admissible)
    (ia : ContinuousOn (fun t => (θ t).A) J) (ib : ContinuousOn (fun t => (θ t).B) J)
    (i0 : ContinuousOn (fun t => (θ t).F 0) J)
    (mass : (∫ s in 0..S.L,ν a s)=(∫ s in 0..S.L,ν b s)) : ν a=ν b := by
  have h (t) (u : t∈J) : (θ t).Positive := fun s => by
    rw [square t u s];exact sq_pos_of_pos (pos _ u _)
  have z : (fun s => ν a s/ν a 0)=(fun s => ν b s/ν b 0) := by
    funext s
    apply (sq_eq_sq₀ (div_pos (pos a x _) (pos a x _)).le (div_pos (pos b y _) (pos b y _)).le).mp
    simp only [div_pow,←square a x,←square b y]
    exact density_ratio c x y h adm ia ib i0 s
  have g := congrArg (fun f : ℝ → ℝ => ∫ s in 0..S.L,f s) z
  rw [intervalIntegral.integral_div,intervalIntegral.integral_div,mass,
    div_eq_div_iff (pos a x 0).ne' (pos b y 0).ne'] at g
  have p : 0 < ∫ s in 0..S.L,ν b s :=
    intervalIntegral.integral_pos S.pos (n b y).continuousOn (fun s _ => (pos b y s).le)
      ⟨0,⟨le_rfl,S.pos.le⟩,pos b y 0⟩
  have i := mul_left_cancel₀ p.ne' g
  funext s
  have o := congrFun z s
  rw [i] at o
  exact (div_left_inj' (pos a x 0).ne').mp o
end Slice
end Similarity

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Similarity.Slice.proportional
#print axioms LengthGrowth.LongChords.Similarity.Slice.equal_middle
#print axioms LengthGrowth.LongChords.Similarity.Slice.fixed_density
