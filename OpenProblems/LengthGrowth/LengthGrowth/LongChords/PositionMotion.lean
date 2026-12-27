import LengthGrowth.LongChords.PositionAverages

/-! # Temporal modulus for double averages in the common clock -/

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
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

structure Coordinate (p : Flow T K M) (c K₀ : ℝ)
    (F U J : ℝ → ℝ → ℝ) : Prop where
  family : ∃ I : Set ℝ,Icc 0 T ⊆ I ∧ Family I F U
  init : F 0 0=0
  small : Material.scale K≤1/2
  axis : ∀ t∈Icc 0 T,∃ m,∃ w : Frenet.Axis c K₀ (Material.scale K) m,
    p.loss t=w.cost ∧ F t=w.X ∧ U t=w.speed ∧ J t=w.stress ∧ total w.q=0

def curve (p : Flow T K M) (F : ℝ → ℝ → ℝ) (s x : ℝ) := F (p.phys s) x

def window (p : Flow T K M) (F : ℝ → ℝ → ℝ) (x h s : ℝ) :=
  avg h (avg h (curve p F s)) x

def speedLimit (T M C h : ℝ) :=
  (4*C+3+3/(2*h))*C*(T+M^2)
variable {K₀ : ℝ} {p : Flow T K M} {F U J : ℝ → ℝ → ℝ}
namespace Coordinate
variable (w₁ : Coordinate p c K₀ F U J)
include w₁

theorem realizes (i : 0≤a) (j : b≤T) : Frenet.Realizes a b c K₀ (scale K) p.loss F U J := by
  obtain ⟨I,l,f⟩ := w₁.family
  have v : Icc a b ⊆ Icc 0 T := Icc_subset_Icc i j
  refine ⟨⟨I,v.trans l,f⟩,?_⟩
  intro t h
  obtain ⟨m,w,z,e,g,k,_⟩ := w₁.axis _ (v h)
  exact ⟨m,w,z,e,g,k⟩

theorem data (i : s∈Icc 0 1) (j : h∈Icc (scale K) 1) (k : Frenet.price c K₀≤C) :
    ∃ w : Frame h (scale K) C (C*(p.loss (p.phys s)+(scale K)^2)),
      curve p F s=w.X ∧ U (p.phys s)=w.speed ∧ J (p.phys s)=w.V ∧
      Periodic w.q ∧ total w.q=0 := by
  obtain ⟨m,w,l,f,u,v,z⟩ := w₁.axis _ (p.within i)
  unfold curve
  rw [l,f,u,v]
  exact ⟨w.frame k j,rfl,funext w.exact_velocity,rfl,w.pq,z⟩

theorem joint : ContinuousOn (Function.uncurry (curve p F)) (Icc 0 1 ×ˢ Icc 0 3) := by
  obtain ⟨I,_,f⟩ := w₁.family
  have e : ContinuousOn (fun x : ℝ × ℝ => p.phys x.1) (Icc 0 1 ×ˢ Icc 0 3) :=
    p.lipschitz.1.continuousOn.comp continuous_fst.continuousOn (fun _ q => q.1)
  exact f.joint.comp_continuousOn (e.prodMk continuous_snd.continuousOn)

theorem spatial (i : s∈Icc 0 1) (j : h∈Icc (scale K) 1) (k : Frenet.price c K₀≤C)
    (l : dist x y≤2*h) : dist (curve p F s x) (curve p F s y)≤2*h*C := by
  obtain ⟨w,e,_⟩ := w₁.data i j k
  rw [e]
  exact w.spatial_modulus l

theorem nearby (i : s∈Icc 0 1) (j : h∈Icc (scale K) 1) (k : Frenet.price c K₀≤C)
    (x : ℝ) : dist (window p F x h s) (curve p F s x)≤2*h*C := by
  obtain ⟨w,e,_⟩ := w₁.data i j k
  rw [window,e]
  exact w.smooth_close _

end Coordinate

end Material
end Recovery

end

/-! ## Rescaling the flux bound in the common clock -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

theorem clock_bound (p : Flow T K M) (i : 0<C) (j : 0<h) (l : scale K≤1)
    (t : ℝ) {v₁ : ℝ}
    (r : |v₁|≤4*C*(C*(p.loss t+(scale K)^2))+3*(C+C*(p.loss t+(scale K)^2)/(2*h))) :
    |v₁*(p.span/(1+p.loss t))|≤speedLimit T M C h := by
  have e := p.pos_loss t
  have y := p.span_pos
  have o : 0<scale K := by have := p.zoom;unfold scale;positivity
  have z : C*(p.loss t+scale K^2)≤C*(1+p.loss t) := by
    apply mul_le_mul_of_nonneg_left _ i.le
    linarith only [pow_le_one₀ o.le l (n:=2)]
  have a : |v₁|≤(4*C+3+3/(2*h))*C*(1+p.loss t) := by
    apply r.trans
    calc
      _ ≤ 4*C*(C*(1+p.loss t))+3*(C*(1+p.loss t)+C*(1+p.loss t)/(2*h)) := by
        have zz : C≤C*(1+p.loss t) := le_mul_of_one_le_right i.le (le_add_of_nonneg_right e)
        exact add_le_add (mul_le_mul_of_nonneg_left z (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add zz (div_le_div_of_nonneg_right z (by positivity))) (by positivity))
      _ = _ := by ring
  rw [abs_mul,abs_of_pos (by positivity : 0<p.span/(1+p.loss t)),←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul a p.span_up y.le (by positivity)).trans_eq (by unfold speedLimit;ring)

theorem mvt {H : ℝ → ℝ} (r : ContinuousOn H (Icc 0 1))
    (l : ∀ x∈Ioo 0 1,∃ v,HasDerivAt H v x ∧ |v|≤C)
    (i : t∈Icc 0 1) (j : s∈Icc 0 1) : dist (H t) (H s)≤C*dist t s := by
  have p (x) (k : x∈Ioo 0 1) : HasDerivAt H (deriv H x) x ∧ |deriv H x|≤C := by
    obtain ⟨v,a,b⟩ := l x k
    rw [a.deriv]
    exact ⟨a,b⟩
  have u {a b : ℝ} (x : a∈Icc 0 1) (y : b∈Icc 0 1) (z : a<b) :
      dist (H b) (H a)≤C*dist b a := by
    obtain ⟨m,v,k⟩ := exists_hasDerivAt_eq_slope H (deriv H) z (r.mono (Icc_subset_Icc x.1 y.2))
      (fun _ h => (p _ (Ioo_subset_Ioo x.1 y.2 h)).1)
    have n := (p _ (Ioo_subset_Ioo x.1 y.2 v)).2
    rw [k,abs_div,abs_of_pos (sub_pos.mpr z),div_le_iff₀ (sub_pos.mpr z)] at n
    rwa [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr z)]
  rcases lt_trichotomy s t with e|rfl|e
  · exact u j i e
  · simp
  · rw [dist_comm,dist_comm t]
    exact u i j e

end Material
end Recovery

end

/-! ## Lipschitz continuity of the twice averaged position in the clock -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
variable {K₀ : ℝ} {p : Flow T K M} {F U J : ℝ → ℝ → ℝ}
namespace Coordinate
variable (w₁ : Coordinate p c K₀ F U J)
include w₁

theorem window_rate (j : h∈Icc (scale K) (1/2)) (k : Frenet.price c K₀≤C) (x)
    (i : t∈Icc 0 1) (v : s∈Icc 0 1) :
    dist (window p F x h t) (window p F x h s)≤speedLimit T M C h*dist t s := by
  obtain ⟨I,e,o⟩ := w₁.family
  have y := (o.smooth h).smooth h
  have a : Continuous fun r => smooth h (smooth h F) r x :=
    y.joint.comp (continuous_id.prodMk continuous_const)
  apply mvt (a.comp_continuousOn p.lipschitz.1.continuousOn) _ i v
  intro r g
  obtain ⟨w,_,l,_,q,n⟩ := w₁.data (Ioo_subset_Icc_self g) (h:=h)
    ⟨j.1,j.2.trans (by norm_num)⟩ k
  have b := (y.material _ (e (p.within (Ioo_subset_Icc_self g))) x).comp r (p.derivative g)
  refine ⟨_,b,clock_bound p w.cpos w.hpos (j.1.trans (j.2.trans (by norm_num))) _ ?_⟩
  change |avg h (avg h (U (p.phys r))) x|≤_
  rw [l]
  exact w.flux_top (by linarith only [j.2]) q n x

end Coordinate
end Material
end Recovery

end

/-! ## Returning to the unaveraged positions -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
variable {K₀ : ℝ} {p : Flow T K M} {F U J : ℝ → ℝ → ℝ}
namespace Coordinate
variable (w₁ : Coordinate p c K₀ F U J)
include w₁

theorem temporal (j : h∈Icc (scale K) (1/2)) (k : Frenet.price c K₀≤C) (x)
    (i : t∈Icc 0 1) (v : s∈Icc 0 1) :
    dist (curve p F t x) (curve p F s x)≤4*h*C+speedLimit T M C h*dist t s := by
  have o : h∈Icc (scale K) 1 := ⟨j.1,j.2.trans (by norm_num)⟩
  have m := dist_triangle (curve p F t x) (window p F x h t) (curve p F s x)
  have n := dist_triangle (window p F x h t) (window p F x h s) (curve p F s x)
  rw [dist_comm (curve p F t x) (window p F x h t)] at m
  linarith only [m,n,w₁.nearby i o k x,w₁.nearby v o k x,w₁.window_rate j k x i v]

theorem modulus (j : h∈Icc (scale K) (1/2)) (k : Frenet.price c K₀≤C)
    (i : t∈Icc 0 1) (v : s∈Icc 0 1) (r : dist x y≤2*h) :
    dist (curve p F t x) (curve p F s y)≤6*h*C+speedLimit T M C h*dist t s := by
  apply (dist_triangle _ (curve p F s x) _).trans
  linarith only [w₁.temporal j k x i v,
    w₁.spatial v (show h∈Icc (scale K) 1 from ⟨j.1,j.2.trans (by norm_num)⟩) k r]

theorem origin (k : Frenet.price c K₀≤C) (x) : |curve p F 0 x|≤C := by
  obtain ⟨n,j,_⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one x 0
  have a : 0∈Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have b : (1/2:ℝ)∈Icc (scale K) 1 := ⟨w₁.small,by norm_num⟩
  obtain ⟨w,u,_⟩ := w₁.data a b k
  have m : Periodic (curve p F 0) := u.symm ▸ w.xper
  have z : curve p F 0 0=0 := by rw [curve,p.initial,w₁.init]
  have i := w₁.spatial a b k (x:=x-n • (1:ℝ)) (y:=0) (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg j.1]
    linarith only [j.2])
  rw [m.sub_zsmul_eq n,z,Real.dist_eq,sub_zero] at i
  linarith only [i]

theorem bound (k : Frenet.price c K₀≤C) (i : t∈Icc 0 1) (x) :
    |curve p F t x|≤3*C+speedLimit T M C (1/2) := by
  have h := w₁.temporal (h:=1/2) ⟨w₁.small,le_rfl⟩ k x i (left_mem_Icc.mpr zero_le_one)
  rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg i.1] at h
  have z := (le_max_left 1 _).trans k
  have u := p.duration
  have e : 0≤speedLimit T M C (1/2) := by
    have := zero_lt_one.trans_le z
    unfold speedLimit
    positivity
  linarith only [h,w₁.origin k x,abs_sub_abs_le_abs_sub (curve p F t x) (curve p F 0 x),
    mul_le_mul_of_nonneg_left i.2 e]

end Coordinate
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Coordinate.realizes
#print axioms LengthGrowth.LongChords.Recovery.Material.Coordinate.spatial
#print axioms LengthGrowth.LongChords.Recovery.Material.Coordinate.nearby
#print axioms LengthGrowth.LongChords.Recovery.Material.clock_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.mvt
#print axioms LengthGrowth.LongChords.Recovery.Material.Coordinate.window_rate
#print axioms LengthGrowth.LongChords.Recovery.Material.Coordinate.modulus
#print axioms LengthGrowth.LongChords.Recovery.Material.Coordinate.bound
