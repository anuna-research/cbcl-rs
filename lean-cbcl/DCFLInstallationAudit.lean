import LeanCbcl.WitnessSyntaxTests
import LeanCbcl.WitnessTrace
import LeanCbcl.InstalledLexerTests

#print axioms CBCL.InstalledSyntax.environmentDCFL
#print axioms CBCL.InstalledSyntax.decode_encode_atom
#print axioms CBCL.InstalledSyntax.encoded_direct_tree
#print axioms CBCL.InstalledSyntax.recognizes_expression
#print axioms CBCL.InstalledSyntax.dcfl_preserved
#print axioms CBCL.InstalledSyntax.dcfl_preserved_many
#print axioms CBCL.InstalledSyntax.verified_fresh_installations_dcfl
#print axioms CBCL.InstalledSyntax.pipeline_verified_fresh
#print axioms CBCL.InstalledSyntax.verified_sequence_unique
#print axioms CBCL.InstalledSyntax.Tests.arbitrary_nesting

#print axioms CBCL.FormalLanguage.FiniteLexer.product_accepts
#print axioms CBCL.FormalLanguage.FiniteLexer.isRealtimeDCFL
#print axioms CBCL.InstalledSyntax.Raw.State.codec
#print axioms CBCL.InstalledSyntax.Raw.codepoint_encodeChar
#print axioms CBCL.InstalledSyntax.Raw.codepoint_scalar
#print axioms CBCL.InstalledSyntax.Raw.nameMatches_word
#print axioms CBCL.InstalledSyntax.Raw.environmentDCFL
#print axioms CBCL.InstalledSyntax.Raw.recognizes_expression
#print axioms CBCL.InstalledSyntax.Raw.check_correct
#print axioms CBCL.InstalledSyntax.Raw.base_dcfl
#print axioms CBCL.InstalledSyntax.Raw.dcfl_preserved
#print axioms CBCL.InstalledSyntax.Raw.dcfl_preserved_many
#print axioms CBCL.InstalledSyntax.Raw.verified_fresh_installations_dcfl

-- Structural witness grammar, production table simulation and R6 trace gates.
#print axioms CBCL.WitnessSyntax.witnessGrammarDCFL
#print axioms CBCL.WitnessSyntax.Installed.tokenDCFL
#print axioms CBCL.WitnessSyntax.Installed.environmentDCFL
#print axioms CBCL.WitnessSyntax.Installed.acceptedInstallationDCFL
#print axioms CBCL.WitnessSyntax.Installed.installation_equivalence
#print axioms CBCL.WitnessSyntax.Installed.installation_projection
#print axioms CBCL.WitnessSyntax.Installed.witnessInstallationDCFL
#print axioms CBCL.WitnessSyntax.Installed.check_correct
#print axioms CBCL.WitnessSyntax.Installed.erase_tree
#print axioms CBCL.WitnessSyntax.Installed.erase_forest
#print axioms CBCL.WitnessSyntax.Installed.raw_table_equivalence
#print axioms CBCL.WitnessSyntax.Native.table_correct
#print axioms CBCL.WitnessSyntax.Native.heads_file
#print axioms CBCL.WitnessSyntax.Native.tag_correct
#print axioms CBCL.WitnessSyntax.Native.row_correct
#print axioms CBCL.WitnessSyntax.Native.accepts_correct
#print axioms CBCL.WitnessSyntax.Native.atom_correct
#print axioms CBCL.WitnessSyntax.Native.list_correct
#print axioms CBCL.WitnessSyntax.Native.initial_correct
#print axioms CBCL.WitnessSyntax.Native.tree_correct
#print axioms CBCL.WitnessSyntax.Native.forest_correct
#print axioms CBCL.WitnessSyntax.Native.rustGrammarEquivalence
#print axioms CBCL.WitnessSyntax.Native.check_correct
#print axioms CBCL.Witness.witnessLocality
#print axioms CBCL.Witness.ready_iff
#print axioms CBCL.Witness.witnessTraceLocality
#print axioms CBCL.Witness.gate_run
#print axioms CBCL.Witness.gateRegular
#print axioms CBCL.Witness.witnessTraceRegular
#print axioms CBCL.Witness.witnessTraceDCFL
#print axioms CBCL.Witness.witnessStoreRegular
#print axioms CBCL.Witness.witnessStoreDCFL
