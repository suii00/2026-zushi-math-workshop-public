// Reuse the previous independent row/column-array solver and compare complete replies.
#define main archive_verifier_main
#include "../../../research-round-10-nov29/pass/independent_dp_4096.cpp"
#undef main

#include <fstream>
#include <set>
#include <string>

using Reply = std::pair<uint64_t, uint64_t>;

static Reply parse_rank(const std::string& text) {
    if (text.empty() || text.size() > 19 || text.find_first_not_of("0123456789abcdef") != std::string::npos)
        throw std::runtime_error("invalid response rank");
    unsigned __int128 rank = 0;
    for (const char ch : text) {
        const unsigned digit = ch <= '9' ? ch-'0' : ch-'a'+10;
        rank = 16*rank + digit;
    }
    if (rank >> 73) throw std::runtime_error("response exceeds 73 bits");
    return {static_cast<uint64_t>(rank >> 9), static_cast<uint64_t>(rank & 511)};
}

static Reply direct_reply(const std::array<unsigned, 3>& head) {
    unsigned omitted = 0, count = 0;
    for (unsigned axis = 0; axis < 3; ++axis) {
        if (head[axis] >= 2048) throw std::runtime_error("head exceeds 11 bits");
        if (head[axis] >= 1024) {
            omitted = axis;
            ++count;
        }
    }
    if (count != 1) throw std::runtime_error("expected one large coordinate");
    const unsigned first = (omitted+1)%3, second = (omitted+2)%3;
    Reply reply{};
    const unsigned offsets[] = {0, 1, 9};
    for (unsigned d = 0; d <= 2; ++d) {
        const unsigned w = 1 << d;
        for (unsigned u = 0; u < w; ++u)
            for (unsigned v = 0; v < w; ++v)
                for (unsigned z = 0; z < w; ++z) {
                    const std::array<unsigned, 3> lo{u, v, z};
                    const unsigned a = w*head[first]+lo[first];
                    const unsigned b = w*head[second]+lo[second];
                    if (pass_c[a][b] != w*head[omitted]+lo[omitted]) continue;
                    const unsigned bit = offsets[d] + (w*w-1-(w*u+v))*w+z;
                    if (bit < 64) reply.first |= UINT64_C(1) << bit;
                    else reply.second |= UINT64_C(1) << (bit-64);
                }
    }
    return reply;
}

int main(int argc, char* argv[]) {
    if (argc != 3) throw std::runtime_error("usage: audit_arms BASE_TSV WITNESS_TSV");
    build_tables_independently();
    verify_direct_legal_moves_small();

    std::ifstream base(argv[1]), new_witnesses(argv[2]);
    if (!base || !new_witnesses) throw std::runtime_error("could not open certificate");
    std::set<Reply> keys;
    uint32_t code;
    std::string key;
    unsigned old_count = 0;
    while (base >> code >> key) {
        const auto computed = sig02_of(code);
        if (computed != parse_rank(key) || !keys.insert(computed).second)
            throw std::runtime_error("incorrect or repeated archived base key");
        ++old_count;
    }
    if (!base.eof() || old_count != 1125517) throw std::runtime_error("invalid base record count");

    std::array<unsigned, 3> head;
    unsigned added = 0;
    while (new_witnesses >> head[0] >> head[1] >> head[2] >> key) {
        const Reply computed = direct_reply(head);
        if (computed != parse_rank(key) || !keys.insert(computed).second)
            throw std::runtime_error("incorrect or repeated new key");
        ++added;
    }
    if (!new_witnesses.eof() || added != 383066) throw std::runtime_error("invalid new record count");
    std::cout << "Independent legal-move DP and cell-by-cell reply check matched " << old_count
              << " archived keys and " << added << " disjoint new keys. State bound "
              << 1833381+added << ".\n";
}
