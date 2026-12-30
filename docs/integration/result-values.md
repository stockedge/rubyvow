# Result and Option runtime semantics

`RubyVow::Runtime::Result` implements `Ok`, `Err`, `Some`, and singleton
`None` values. `Ok(nil)`, `Ok(false)`, `Some(nil)`, `Some(false)`, and `None`
remain distinct. `attempt(E)` catches only `E` and its subclasses, leaving
other exceptions and effects visible. `unwrap!` returns `Ok` values and
re-raises the same exception carried by `Err`. `or_else` evaluates its fallback
once for `Err` or `None`; it leaves `Ok` and `Some` values alone.

T43 checks these cases and runs a real Rails transaction control. Returning an
`Err` as a normal value commits the transaction. Calling `unwrap!` inside the
transaction raises the original exception and rolls back. This records the
difference between a Result value and a Ruby exception; it does not give
`Err` implicit rollback semantics.

T45 is the finite trace property suite. Its report is scoped to the submitted
history, and incomplete traces or exhausted order bounds remain `UNKNOWN`.
