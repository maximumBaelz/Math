import Main
import PaperAudit

/-! Run only after building Main. No premise is supplied to the two examples. -/

example : PaperAudit.rainbow := ALWZ.conjecture_51
example : PaperAudit.marked := ALWZ.conjecture_52

run_cmd PaperAudit.inspectProof ``OAI.Combinatorics.Sunflower.erdosRadoSunflower []
run_cmd PaperAudit.inspectProof ``ALWZ.both
  [``ALWZ.via_upstream, ``OAI.Combinatorics.Sunflower.erdosRadoSunflower]
run_cmd PaperAudit.inspectProof ``ALWZ.conjecture_51 [``ALWZ.both]
run_cmd PaperAudit.inspectProof ``ALWZ.conjecture_52 [``ALWZ.both]

#print ALWZ.both
#print ALWZ.conjecture_51
#print ALWZ.conjecture_52

