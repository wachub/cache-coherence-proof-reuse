"""Validate the complete response to a single SMT-LIB check-sat query."""


def single_check_sat_status(output: str) -> str:
    lines = [line.strip() for line in output.splitlines() if line.strip()]
    if len(lines) != 1 or lines[0] not in ('sat', 'unsat', 'unknown'):
        raise RuntimeError(f'Unexpected Z3 output for one check-sat: {output[:2000]!r}')
    return lines[0]
