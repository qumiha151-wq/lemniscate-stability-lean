import LengthGrowth.LongChords.PositionMotion

/-! # Uniform compactness of rescaled positions -/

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
open Phase.Transport
variable {k₁ : ℕ → ℝ} {τ m₁ U : ℝ → ℝ} {Δ : ℝ} {j : ℕ → ℕ}
variable {ps : ∀ n,Flow T (k₁ n) M}
variable {K₀ : ℝ} {F U J : ℕ → ℝ → ℝ → ℝ}
  (hi : Tendsto k₁ atTop atTop)
  (co : ∀ n,Coordinate (ps n) c K₀ (F n) (U n) (J n))
  (enough : Frenet.price c K₀≤C)
include hi co enough

theorem position_tight : Compactness.Tight (Icc 0 1 ×ˢ Icc 0 3)
    (fun n => Function.uncurry (curve (ps n) (F n))) := by
  intro e z
  have v := zero_lt_one.trans_le ((le_max_left 1 _).trans enough)
  let h := min (1/2) (e/(12*C))
  have i : 0<h := lt_min (by norm_num) (by positivity)
  have h₁ : 6*h*C≤e/2 := by
    have l := (le_div_iff₀ (show 0<12*C by positivity)).mp
      (show h≤e/(12*C) from min_le_right _ _)
    linarith only [l]
  have a := (ps 0).duration
  have k : 0<speedLimit T M C h := by unfold speedLimit;positivity
  have l : Tendsto (fun n => scale (k₁ n)) atTop (𝓝 0) := by
    simpa only [scale,one_div,Pi.inv_def,Function.comp_def] using
      ((tendsto_pow_atTop (by decide : 2≠0)).comp hi).inv_tendsto_atTop
  refine ⟨min (2*h) (e/2/speedLimit T M C h),lt_min (by positivity) (by positivity),?_⟩
  filter_upwards [l.eventually (gt_mem_nhds i)] with n j
  rintro ⟨t,x⟩ ⟨t₁,_⟩ ⟨s,y⟩ ⟨s₁,_⟩ r
  rw [Prod.dist_eq,max_lt_iff] at r
  have d := (lt_div_iff₀ k).mp (lt_of_lt_of_le r.1 (min_le_right _ _))
  have b := (co n).modulus (h:=h) ⟨j.le,min_le_left _ _⟩ enough t₁ s₁
    (x:=x) (y:=y) (r.2.le.trans (min_le_left _ _))
  apply b.trans_lt
  dsimp only at d
  linarith only [h₁,d]

theorem position_extract :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ Y : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry Y) (Icc 0 1 ×ˢ Icc 0 3) ∧
      TendstoUniformlyOn (fun n => Function.uncurry (curve (ps (j n)) (F (j n))))
        (Function.uncurry Y) atTop (Icc 0 1 ×ˢ Icc 0 3) := by
  obtain ⟨j,a,Y,b,d⟩ := Compactness.subsequence (isCompact_Icc.prod isCompact_Icc)
    (fun n x i => (co n).bound enough i.1 x.2) (fun n => (co n).joint)
    (position_tight hi co enough)
  exact ⟨j,a,Function.curry Y,b,d⟩

end Material
end Recovery

end

/-! ## The spatial Lipschitz bound of the limiting position -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Phase.Transport
variable {k₁ : ℕ → ℝ} {τ m₁ U : ℝ → ℝ} {Δ : ℝ} {j : ℕ → ℕ}
variable {ps : ∀ n,Flow T (k₁ n) M}
variable {K₀ : ℝ} {F U J : ℕ → ℝ → ℝ → ℝ}
  (hi : Tendsto k₁ atTop atTop)
  (co : ∀ n,Coordinate (ps n) c K₀ (F n) (U n) (J n))
  (enough : Frenet.price c K₀≤C)
include hi co enough


theorem distance_bound {Y : ℝ → ℝ → ℝ}
    (q : TendstoUniformlyOn (fun n => Function.uncurry (curve (ps n) (F n)))
      (Function.uncurry Y) atTop (Icc 0 1 ×ˢ Icc 0 3))
    (i : t∈Icc 0 1) (j : x∈Icc 0 3) (k : y∈Icc 0 3) :
    dist (Y t x) (Y t y)≤C*dist x y := by
  by_cases e : x=y
  · simp [e]
  have p : 0<dist x y := dist_pos.mpr e
  have a := zero_lt_one.trans_le ((le_max_left 1 _).trans enough)
  have v : Tendsto (fun n => scale (k₁ n)) atTop (𝓝 0) := by
    simpa only [scale,one_div,Pi.inv_def,Function.comp_def] using
      ((tendsto_pow_atTop (by decide : 2≠0)).comp hi).inv_tendsto_atTop
  apply le_of_tendsto ((q.tendsto_at (x:=(t,x)) ⟨i,j⟩).dist (q.tendsto_at (x:=(t,y)) ⟨i,k⟩))
  filter_upwards [v.eventually (gt_mem_nhds (half_pos p))] with n u
  by_cases b : dist x y≤2
  · have s := (co n).spatial i (h:=dist x y/2) ⟨u.le,by linarith only [b]⟩ enough
      (x:=x) (y:=y) (by linarith)
    exact s.trans_eq (by ring)
  obtain ⟨m,r,_⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one (x-y) 0
  have h : (1/2:ℝ)∈Icc (scale (k₁ n)) 1 := ⟨(co n).small,by norm_num⟩
  obtain ⟨w,l,_⟩ := (co n).data i h enough
  have f : Periodic (curve (ps n) (F n) t) := l.symm ▸ w.xper
  have g : dist (x-m • (1:ℝ)) y≤2*(1/2) := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [r.1,r.2]
  have s := (co n).spatial i h enough g
  rw [f.sub_zsmul_eq m] at s
  exact s.trans (by nlinarith only [a,not_le.mp b])

end Material
end Recovery

end

/-! ## Simultaneous extraction of both components, time and energy -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Phase.Transport
variable {k₁ : ℕ → ℝ} {τ m₁ U : ℝ → ℝ} {Δ : ℝ} {j : ℕ → ℕ}
variable {ps : ∀ n,Flow T (k₁ n) M}
variable {K₀ : ℝ} {F U J : ℕ → ℝ → ℝ → ℝ}
  (hi : Tendsto k₁ atTop atTop)
  (co : ∀ n,Coordinate (ps n) c K₀ (F n) (U n) (J n))
  (enough : Frenet.price c K₀≤C)
include hi co enough


variable {F₂ U₂ J₂ : ℕ → ℝ → ℝ → ℝ}
  (co₂ : ∀ n,Coordinate (ps n) c K₀ (F₂ n) (U₂ n) (J₂ n))
include co₂

def Converge (ps : ∀ n,Flow T (k₁ n) M) (F : ℕ → ℝ → ℝ → ℝ)
    (C : ℝ) (Y : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry Y) (Icc 0 1 ×ˢ Icc 0 3) ∧
  TendstoUniformlyOn (fun n => Function.uncurry (curve (ps n) (F n)))
    (Function.uncurry Y) atTop (Icc 0 1 ×ˢ Icc 0 3) ∧
  ∀ t∈Icc (0:ℝ) 1,∀ x∈Icc (0:ℝ) 3,∀ y∈Icc (0:ℝ) 3,dist (Y t x) (Y t y)≤C*dist x y

theorem position_subsequence :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ τ m₁ Y Y₂,
      Clocks (k₁:=k₁ ∘ j) (fun n => ps (j n)) τ m₁ ∧
      Converge (k₁:=k₁ ∘ j) (fun n => ps (j n)) (F ∘ j) C Y ∧
      Converge (k₁:=k₁ ∘ j) (fun n => ps (j n)) (F₂ ∘ j) C Y₂ := by
  obtain ⟨i,ai,τ,m₁,p⟩ := extraction ps
  obtain ⟨j,aj,Y,b,d⟩ := position_extract (ps:=fun n => ps (i n))
    (F:=F ∘ i) (U:=U ∘ i) (J:=J ∘ i) (hi.comp ai.tendsto_atTop) (fun n => co (i n)) enough
  have l := ai.comp aj
  have r := hi.comp l.tendsto_atTop
  obtain ⟨k,ak,Y₂,b₂,d₂⟩ := position_extract (ps:=fun n => ps (i (j n)))
    (F:=F₂ ∘ i ∘ j) (U:=U₂ ∘ i ∘ j) (J:=J₂ ∘ i ∘ j) r (fun n => co₂ (i (j n))) enough
  have v := (aj.comp ak).tendsto_atTop
  refine ⟨i ∘ j ∘ k,l.comp ak,τ,m₁,Y,Y₂,
    ⟨Sequence.reindex v p.physical,Sequence.reindex v p.energy⟩,
    ⟨b,?_,?_⟩,b₂,d₂,?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε h
    exact ak.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp d _ h)
  · intro t o x u y w
    exact distance_bound (ps:=fun n => ps (i (j n))) (F:=F ∘ i ∘ j) (U:=U ∘ i ∘ j)
      (J:=J ∘ i ∘ j) r (fun n => co (i (j n))) enough d o u w
  · intro t o x u y w
    exact distance_bound (ps:=fun n => ps (i (j (k n)))) (F:=F₂ ∘ i ∘ j ∘ k)
      (U:=U₂ ∘ i ∘ j ∘ k) (J:=J₂ ∘ i ∘ j ∘ k) (r.comp ak.tendsto_atTop)
      (fun n => co₂ (i (j (k n)))) enough d₂ o u w

end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.position_tight
#print axioms LengthGrowth.LongChords.Recovery.Material.position_extract
#print axioms LengthGrowth.LongChords.Recovery.Material.distance_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.position_subsequence
