import SolitonClassification.PhysicalGlobalExistence
import SolitonClassification.InflectionJetRates

noncomputable section
namespace ClosedSimilarity.JetSampling

theorem sharp_inflection_1 :
    ∃(u : PeriodicSupportProfile 1 0 0) (v : PeriodicSupportProfile 2 0 0),
      (∀i≤4,sample u 0 i=sample v 0 i) ∧ sample u 0 5=-1 ∧ sample v 0 5=1 ∧
      (∀i<1,sample u 0 i=0) ∧ sample u 0 1=1 := by
  obtain ⟨u,hu⟩:=PhysicalFlow.realizes 1 0 ![0,1,0,0]
  have uk : u.k 0=0 := congrFun hu 0
  have uv : u.v 0=1 := congrFun hu 1
  have up : u.p 0=0 := congrFun hu 2
  have uq : u.q 0=0 := congrFun hu 3
  have u0 : sample u 0 0=0 := by
    rw [sample,eval0]
    norm_num [coordinate0,uk,uv,up,uq]
  have u1 : sample u 0 1=1 := by
    rw [sample,eval1]
    norm_num [coordinate1,uk,uv,up,uq]
  have u2 : sample u 0 2=0 := by
    rw [sample,eval2]
    norm_num [coordinate2,uk,uv,up,uq]
  have u3 : sample u 0 3=0 := by
    rw [sample,eval3]
    norm_num [coordinate3,uk,uv,up,uq]
  have u4 : sample u 0 4=0 := by
    rw [sample,eval4]
    norm_num [coordinate4,uk,uv,up,uq]
  have u5 : sample u 0 5=-1 := by
    rw [sample,eval5]
    norm_num [coordinate5,uk,uv,up,uq]
  obtain ⟨v,hv⟩:=PhysicalFlow.realizes 2 0 ![0,1,0,0]
  have vk : v.k 0=0 := congrFun hv 0
  have vv : v.v 0=1 := congrFun hv 1
  have vp : v.p 0=0 := congrFun hv 2
  have vq : v.q 0=0 := congrFun hv 3
  have v0 : sample v 0 0=0 := by
    rw [sample,eval0]
    norm_num [coordinate0,vk,vv,vp,vq]
  have v1 : sample v 0 1=1 := by
    rw [sample,eval1]
    norm_num [coordinate1,vk,vv,vp,vq]
  have v2 : sample v 0 2=0 := by
    rw [sample,eval2]
    norm_num [coordinate2,vk,vv,vp,vq]
  have v3 : sample v 0 3=0 := by
    rw [sample,eval3]
    norm_num [coordinate3,vk,vv,vp,vq]
  have v4 : sample v 0 4=0 := by
    rw [sample,eval4]
    norm_num [coordinate4,vk,vv,vp,vq]
  have v5 : sample v 0 5=1 := by
    rw [sample,eval5]
    norm_num [coordinate5,vk,vv,vp,vq]
  refine ⟨u,v,?_,u5,v5,?_,u1⟩
  · intro i hi
    interval_cases i
    · exact u0.trans v0.symm
    · exact u1.trans v1.symm
    · exact u2.trans v2.symm
    · exact u3.trans v3.symm
    · exact u4.trans v4.symm
  · intro i hi
    interval_cases i
    · exact u0

#print axioms sharp_inflection_1

theorem sharp_inflection_2 :
    ∃(u : PeriodicSupportProfile 1 0 0) (v : PeriodicSupportProfile 2 0 0),
      (∀i≤5,sample u 0 i=sample v 0 i) ∧ sample u 0 6=3 ∧ sample v 0 6=6 ∧
      (∀i<2,sample u 0 i=0) ∧ sample u 0 2=1 := by
  obtain ⟨u,hu⟩:=PhysicalFlow.realizes 1 0 ![0,0,-1,0]
  have uk : u.k 0=0 := congrFun hu 0
  have uv : u.v 0=0 := congrFun hu 1
  have up : u.p 0=-1 := congrFun hu 2
  have uq : u.q 0=0 := congrFun hu 3
  have u0 : sample u 0 0=0 := by
    rw [sample,eval0]
    norm_num [coordinate0,uk,uv,up,uq]
  have u1 : sample u 0 1=0 := by
    rw [sample,eval1]
    norm_num [coordinate1,uk,uv,up,uq]
  have u2 : sample u 0 2=1 := by
    rw [sample,eval2]
    norm_num [coordinate2,uk,uv,up,uq]
  have u3 : sample u 0 3=0 := by
    rw [sample,eval3]
    norm_num [coordinate3,uk,uv,up,uq]
  have u4 : sample u 0 4=0 := by
    rw [sample,eval4]
    norm_num [coordinate4,uk,uv,up,uq]
  have u5 : sample u 0 5=0 := by
    rw [sample,eval5]
    norm_num [coordinate5,uk,uv,up,uq]
  have u6 : sample u 0 6=3 := by
    rw [sample,eval6]
    norm_num [coordinate6,uk,uv,up,uq]
  obtain ⟨v,hv⟩:=PhysicalFlow.realizes 2 0 ![0,0,(-1/2:ℝ),0]
  have vk : v.k 0=0 := congrFun hv 0
  have vv : v.v 0=0 := congrFun hv 1
  have vp : v.p 0=(-1/2:ℝ) := congrFun hv 2
  have vq : v.q 0=0 := congrFun hv 3
  have v0 : sample v 0 0=0 := by
    rw [sample,eval0]
    norm_num [coordinate0,vk,vv,vp,vq]
  have v1 : sample v 0 1=0 := by
    rw [sample,eval1]
    norm_num [coordinate1,vk,vv,vp,vq]
  have v2 : sample v 0 2=1 := by
    rw [sample,eval2]
    norm_num [coordinate2,vk,vv,vp,vq]
  have v3 : sample v 0 3=0 := by
    rw [sample,eval3]
    norm_num [coordinate3,vk,vv,vp,vq]
  have v4 : sample v 0 4=0 := by
    rw [sample,eval4]
    norm_num [coordinate4,vk,vv,vp,vq]
  have v5 : sample v 0 5=0 := by
    rw [sample,eval5]
    norm_num [coordinate5,vk,vv,vp,vq]
  have v6 : sample v 0 6=6 := by
    rw [sample,eval6]
    norm_num [coordinate6,vk,vv,vp,vq]
  refine ⟨u,v,?_,u6,v6,?_,u2⟩
  · intro i hi
    interval_cases i
    · exact u0.trans v0.symm
    · exact u1.trans v1.symm
    · exact u2.trans v2.symm
    · exact u3.trans v3.symm
    · exact u4.trans v4.symm
    · exact u5.trans v5.symm
  · intro i hi
    interval_cases i
    · exact u0
    · exact u1

#print axioms sharp_inflection_2

theorem sharp_inflection_3 :
    ∃(u : PeriodicSupportProfile 1 1 0) (v : PeriodicSupportProfile 2 1 0),
      (∀i≤6,sample u 0 i=sample v 0 i) ∧ sample u 0 7=-4 ∧ sample v 0 7=-8 ∧
      (∀i<3,sample u 0 i=0) ∧ sample u 0 3=-1 := by
  obtain ⟨u,hu⟩:=PhysicalFlow.realizes 1 1 ![0,0,0,0]
  have uk : u.k 0=0 := congrFun hu 0
  have uv : u.v 0=0 := congrFun hu 1
  have up : u.p 0=0 := congrFun hu 2
  have uq : u.q 0=0 := congrFun hu 3
  have u0 : sample u 0 0=0 := by
    rw [sample,eval0]
    norm_num [coordinate0,uk,uv,up,uq]
  have u1 : sample u 0 1=0 := by
    rw [sample,eval1]
    norm_num [coordinate1,uk,uv,up,uq]
  have u2 : sample u 0 2=0 := by
    rw [sample,eval2]
    norm_num [coordinate2,uk,uv,up,uq]
  have u3 : sample u 0 3=-1 := by
    rw [sample,eval3]
    norm_num [coordinate3,uk,uv,up,uq]
  have u4 : sample u 0 4=0 := by
    rw [sample,eval4]
    norm_num [coordinate4,uk,uv,up,uq]
  have u5 : sample u 0 5=0 := by
    rw [sample,eval5]
    norm_num [coordinate5,uk,uv,up,uq]
  have u6 : sample u 0 6=0 := by
    rw [sample,eval6]
    norm_num [coordinate6,uk,uv,up,uq]
  have u7 : sample u 0 7=-4 := by
    rw [sample,eval7]
    norm_num [coordinate7,uk,uv,up,uq]
  obtain ⟨v,hv⟩:=PhysicalFlow.realizes 2 1 ![0,0,0,0]
  have vk : v.k 0=0 := congrFun hv 0
  have vv : v.v 0=0 := congrFun hv 1
  have vp : v.p 0=0 := congrFun hv 2
  have vq : v.q 0=0 := congrFun hv 3
  have v0 : sample v 0 0=0 := by
    rw [sample,eval0]
    norm_num [coordinate0,vk,vv,vp,vq]
  have v1 : sample v 0 1=0 := by
    rw [sample,eval1]
    norm_num [coordinate1,vk,vv,vp,vq]
  have v2 : sample v 0 2=0 := by
    rw [sample,eval2]
    norm_num [coordinate2,vk,vv,vp,vq]
  have v3 : sample v 0 3=-1 := by
    rw [sample,eval3]
    norm_num [coordinate3,vk,vv,vp,vq]
  have v4 : sample v 0 4=0 := by
    rw [sample,eval4]
    norm_num [coordinate4,vk,vv,vp,vq]
  have v5 : sample v 0 5=0 := by
    rw [sample,eval5]
    norm_num [coordinate5,vk,vv,vp,vq]
  have v6 : sample v 0 6=0 := by
    rw [sample,eval6]
    norm_num [coordinate6,vk,vv,vp,vq]
  have v7 : sample v 0 7=-8 := by
    rw [sample,eval7]
    norm_num [coordinate7,vk,vv,vp,vq]
  refine ⟨u,v,?_,u7,v7,?_,u3⟩
  · intro i hi
    interval_cases i
    · exact u0.trans v0.symm
    · exact u1.trans v1.symm
    · exact u2.trans v2.symm
    · exact u3.trans v3.symm
    · exact u4.trans v4.symm
    · exact u5.trans v5.symm
    · exact u6.trans v6.symm
  · intro i hi
    interval_cases i
    · exact u0
    · exact u1
    · exact u2

#print axioms sharp_inflection_3

end ClosedSimilarity.JetSampling
