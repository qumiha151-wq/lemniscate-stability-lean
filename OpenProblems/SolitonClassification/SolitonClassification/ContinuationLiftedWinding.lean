import SolitonClassification.ContinuationWinding
import SolitonClassification.ContinuationCovering

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Function Metric
open scoped Topology unitInterval Classical
namespace ClosedSimilarity.CurvatureContinuation

theorem periodic_log_lift {B:Set ℂ} {E:Type*} [TopologicalSpace E] {p:E→(Bᶜ:Set ℂ)}
    (cover:IsCoveringMap p) {x y:ℂ} {R:ℝ} (hR:0<R)
    (free:∀s∈ball x R,s≠x → s∉B) (hy:y∈ball x R) (ny:y≠x)
    (e:E) (pe:(p e:ℂ)=y) (finiteOrbit:(windingEnds (fun h=>(p h:ℂ)) x y e).Finite) :
    ∃q:ℕ,0<q ∧ ∃L:ℂ→E,L (Complex.log (y-x))=e ∧
      (∀z:ℂ,‖Complex.exp z‖<R → ContinuousAt L z) ∧
      (∀z:ℂ,‖Complex.exp z‖<R → (p (L z):ℂ)=x+Complex.exp z) ∧
      Periodic L (q*turn) ∧ ∀z:ℂ,Joined e (L z) := by
  let D:=logDisk R
  have yn : y-x≠0 := sub_ne_zero.mpr ny
  have at0 : Complex.log (y-x)∈D := by
    change ‖Complex.exp _‖<R
    rw [Complex.exp_log yn]
    exact (mem_ball_iff_norm.mp hy)
  let z₀:D := ⟨Complex.log (y-x),at0⟩
  let : ContractibleSpace D := (logDisk_convex hR).contractibleSpace ⟨_,at0⟩
  let : LocallyPathConnectedSpace D := (logDisk_open R).locallyPathConnectedSpace
  have image (t:D) : x+Complex.exp t∈Bᶜ := by
    refine free _ ?_ (by simp)
    change dist (x+Complex.exp t) x<R
    simpa only [dist_eq_norm,add_sub_cancel_left] using (show ‖Complex.exp (t:ℂ)‖<R from t.2)
  let inc : C(D,(Bᶜ:Set ℂ)) := ⟨fun t=>⟨x+Complex.exp t,image t⟩,by fun_prop⟩
  have basepoint : p e=inc z₀ := by
    apply Subtype.ext
    change (p e:ℂ)=x+Complex.exp (Complex.log (y-x))
    rw [pe,Complex.exp_log yn]
    ring
  obtain ⟨S,⟨initial,over⟩,_⟩ := cover.existsUnique_continuousMap_lifts inc z₀ e basepoint
  have base (t:D) : (p (S t):ℂ)=x+Complex.exp t := congrArg Subtype.val (congrFun over t)
  let seq (n:ℕ) := S (windingTrack z₀ n 1)
  have member (n:ℕ) : seq n∈windingEnds (fun h=>(p h:ℂ)) x y e := by
    refine ⟨n,⟨fun t=>S (windingTrack z₀ n t),S.continuous.comp (windingTrack_continuous ..)⟩,
      ?_,rfl,?_⟩
    · change S (windingTrack z₀ n 0)=e
      rw [windingTrack_zero,initial]
    · intro t
      change (p (S (windingTrack z₀ n t)):ℂ)=_
      rw [base]
      change x+Complex.exp (Complex.log (y-x)+_)=_
      rw [Complex.exp_add,Complex.exp_log yn]
  obtain ⟨i,j,lt,same⟩:=winding_pigeonhole finiteOrbit seq member
  let q:=j-i
  have hq : 0<q := Nat.sub_pos_of_lt lt
  have step : (i:ℂ)+(q:ℂ)=(j:ℂ) := by exact_mod_cast (show i+q=j by omega)
  have shift_mem (z:ℂ) : z+(q:ℂ)*turn∈D ↔ z∈D := by
    change ‖Complex.exp _‖<R ↔ ‖Complex.exp z‖<R
    rw [show ‖Complex.exp (z+(q:ℂ)*turn)‖=‖Complex.exp z‖ by simpa only [Complex.ofReal_natCast] using shifted_norm z (q:ℝ)]
  let shift (t:D) : D := ⟨t.1+(q:ℂ)*turn,(shift_mem t).mpr t.2⟩
  have shiftCont : Continuous shift := by apply Continuous.subtype_mk;fun_prop
  have right : p ∘ (fun t:D=>S (shift t)) = p ∘ S := by
    funext t
    apply Subtype.ext
    change (p (S (shift t)):ℂ)=(p (S t):ℂ)
    rw [base,base]
    change x+Complex.exp ((t:ℂ)+(q:ℂ)*turn)=x+Complex.exp (t:ℂ)
    rw [Complex.exp_add,exp_nat_turn,mul_one]
  have node : shift (windingTrack z₀ i 1)=windingTrack z₀ j 1 := by
    apply Subtype.ext
    change (windingTrack z₀ i 1:ℂ)+(q:ℂ)*turn=(windingTrack z₀ j 1:ℂ)
    rw [windingTrack_one,windingTrack_one]
    linear_combination turn*step
  have eqS : (fun t:D=>S (shift t))=S :=
    cover.eq_of_comp_eq (S.continuous.comp shiftCont) S.continuous right (windingTrack z₀ i 1)
      (by rw [node];exact same.symm)
  let L (z:ℂ) := if hz:z∈D then S ⟨z,hz⟩ else e
  have lv (t:D) : L t=S t := dif_pos t.2
  have cont (z:ℂ) (hz:z∈D) : ContinuousAt L z := by
    let t:D:=⟨z,hz⟩
    change Tendsto L (𝓝 (t:ℂ)) (𝓝 (L t))
    rw [←(logDisk_open R).isOpenEmbedding_subtypeVal.map_nhds_eq t,tendsto_map'_iff,lv]
    change Tendsto (fun u:D=>L u) (𝓝 t) (𝓝 (S t))
    exact S.continuous.continuousAt.tendsto.congr' (Eventually.of_forall (fun u=>(lv u).symm))
  refine ⟨q,hq,L,(lv z₀).trans initial,cont,fun z hz=>?_,?_,?_⟩
  · exact (congrArg (fun h:E=>(p h:ℂ)) (lv ⟨z,hz⟩)).trans (base ⟨z,hz⟩)
  · intro z
    by_cases hz:z∈D
    · exact (lv (shift ⟨z,hz⟩)).trans ((congrFun eqS ⟨z,hz⟩).trans (lv ⟨z,hz⟩).symm)
    · simp only [L,dif_neg hz,dif_neg (fun h=>(hz ((shift_mem z).mp h)))]
  · intro z
    by_cases hz:z∈D
    · rw [show L z=S ⟨z,hz⟩ from lv ⟨z,hz⟩,←initial]
      exact (PathConnectedSpace.joined z₀ (⟨z,hz⟩:D)).map S.continuous
    · simpa [L,hz] using (show Joined e e from Joined.refl e)

#print axioms periodic_log_lift
end ClosedSimilarity.CurvatureContinuation
