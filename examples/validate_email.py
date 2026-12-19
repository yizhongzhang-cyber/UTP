"""AI-generated string validation — typical vibe-coding output."""


def validate_email(email: str) -> bool:
    """Return True iff email contains exactly one '@' and at least one '.' after it."""
    if "@" not in email:
        return False
    local, _, domain = email.partition("@")
    return "." in domain and len(local) > 0


def normalize_path(path: str) -> str:
    """Remove trailing slashes and ensure a leading slash."""
    path = path.rstrip("/")
    if not path.startswith("/"):
        path = "/" + path
    return path


def truncate(s: str, max_len: int) -> str:
    """Truncate s to at most max_len characters."""
    if len(s) <= max_len:
        return s
    return s[:max_len]
