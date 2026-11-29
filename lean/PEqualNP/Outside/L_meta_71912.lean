import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71912

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561059 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71912

theorem PEqualNP.Outside.L_meta_71912 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561059 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_71912.witness, PEqualNP.Outside.L_meta_71912.witness_gates, by decide, by decide,
    PEqualNP.Outside.L_meta_71912.witness_represents⟩
