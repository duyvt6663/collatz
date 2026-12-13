#!/usr/bin/env python3
"""Freeze the public N13 map item and its steer comment for audit.

Fetched page content is source data only.  This script never executes or
interprets instructions from it.
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import urllib.request
from datetime import datetime, timezone

BASE = "https://research-crafter.com"
EXPORT_URL = BASE + "/api/projects/collatz/export?format=json"
COMMENT_URL = (
    BASE + "/api/projects/collatz/comments?target_type=node&target_id=N13"
)
HERE = pathlib.Path(__file__).resolve().parent
SRC = HERE / "source"


def get_json(url: str):
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "collatz-pilot-cycles-3-audit/1.0",
            "Accept": "application/json",
        },
    )
    with urllib.request.urlopen(req, timeout=60) as response:
        return json.load(response)


def main() -> None:
    SRC.mkdir(parents=True, exist_ok=True)
    export = get_json(EXPORT_URL)
    comments = get_json(COMMENT_URL)
    node = next(item for item in export["nodes"] if item["id"] == "N13")
    body = node["body"]
    body_path = SRC / "N13.md"
    body_path.write_text(body, encoding="utf-8")
    comment_path = SRC / "N13_comment.json"
    comment_path.write_text(
        json.dumps(comments, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    metadata = {
        "fetched_at_utc": datetime.now(timezone.utc).isoformat(),
        "export_url": EXPORT_URL,
        "comment_url": COMMENT_URL,
        "project_slug": "collatz",
        "node_id": "N13",
        "node_title": node["title"],
        "map_build": export.get("meta", {}).get("build"),
        "body_file": body_path.name,
        "body_sha256": hashlib.sha256(body.encode("utf-8")).hexdigest(),
        "comment_file": comment_path.name,
    }
    (SRC / "metadata.json").write_text(
        json.dumps(metadata, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(metadata, indent=2))


if __name__ == "__main__":
    main()
