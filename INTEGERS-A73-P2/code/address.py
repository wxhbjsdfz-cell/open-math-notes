"""Command-line interface. Examples are in the problem README."""
import argparse
import json

from ppq import decode, follow, locate
from rank import level_size, rank, unrank


def main() -> None:
    parser = argparse.ArgumentParser(description="Addresses in the Integers A73 PPQ tree")
    mode = parser.add_subparsers(dest="command", required=True)
    find = mode.add_parser("find", help="height first, three signed legs in any order")
    find.add_argument("point", type=int, nargs=4)
    find.add_argument("--plain", action="store_true", help="also expand the path and compute its rank")
    read = mode.add_parser("read", help="read a plain address")
    read.add_argument("path", type=int, nargs="*")
    seek = mode.add_parser("seek", help="select a zero-based global index")
    seek.add_argument("index", type=int)
    count = mode.add_parser("count", help="width and minimum height of a level")
    count.add_argument("depth", type=int)
    args = parser.parse_args()
    try:
        if args.command == "find":
            a = locate(args.point)
            if decode(a.blocks) != a.representative:
                raise ArithmeticError("decoded point mismatch")
            out = {"point": a.representative, "depth": a.depth, "blocks": a.blocks}
            if args.plain:
                if a.depth > 5000:
                    parser.error("plain CLI output limited to 5000 edges, use the Python API")
                word = tuple(a.expand())
                out.update(path=word, index=rank(word))
        elif args.command == "count":
            k = args.depth
            out = {"depth": k, "width": level_size(k), "min_height": 1+(k+1)**2//2}
        else:
            word = unrank(args.index) if args.command == "seek" else tuple(args.path)
            out = {"point": follow(word), "path": word, "index": rank(word)}
        print(json.dumps(out))
    except ValueError as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
