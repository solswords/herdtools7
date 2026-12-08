type State of record {words: array[[2]] of bits(4), flag: boolean};

readonly func idx(x: integer) => integer
begin
    let seen = x;
    return seen;
end;

func main() => integer
begin
    var state: State;
    let i = 1;
    let offset = 2;
    let replacement = '11';
    state.words[[idx(i)]][offset+:2] = replacement;
    assert state.words[[0]] == '0000';
    assert state.flag == FALSE;
    return if state.words[[1]] == '1100' then 1 else 0;
end;
