# CBCL 0.3.1 user guide language review

The review covers the homepage and 25 guide articles, including the state reference. The reference standard is [ASD-STE100 Issue 9](https://www.asd-ste100.org/assets/files/ASD-STE100_ISSUE9.pdf). Commands, program text, literal output, filenames, and source titles keep their original spelling.

| Check | Result |
|---|---|
| Procedures | The review separated sequential actions. The migration procedure now identifies the references, changes their addresses, and checks the new history in numbered steps. |
| Sentence and paragraph length | The rendered-text screen found no prose sentences above 25 words, no flagged instructions above 20 words, and no prose paragraphs above six sentences. The screen treats code identifiers as technical names and counts table cells separately. |
| Word choice | The review used the Issue 9 dictionary to revise general terms, including “choose”, “inspect”, and “retain”. The guide now uses “select”, “examine”, and “keep” for those meanings. |
| Technical terms | The guide defines *dialect*, *act*, *thread*, *cast*, and *projection*. The language reference preserves the exact names of verbs, fields, and rules. |
| Complete Issue 9 conformance | Unverified. The review did not establish the approved meaning and part of speech for every word in context. The length checks cannot establish this result. |

The Rust and JavaScript quick starts used the published 0.3.1 packages. The runtime accepted the documented lunch-poll proposal with the installed dialect. These checks establish example behavior independently of the language review.
