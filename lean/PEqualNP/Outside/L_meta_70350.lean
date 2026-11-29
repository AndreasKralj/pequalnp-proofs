import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70350

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15863905 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70350

theorem PEqualNP.Outside.L_meta_70350 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15863905 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_70350.witness, PEqualNP.Outside.L_meta_70350.witness_gates, by decide,
    by decide, PEqualNP.Outside.L_meta_70350.witness_represents⟩
