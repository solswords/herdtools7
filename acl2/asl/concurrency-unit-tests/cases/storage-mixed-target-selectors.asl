func main() => integer
begin
    var a: array[[2]] of integer;
    var word = '0000';
    var i: integer = 0;
    let j = 2;
    (i, -, a[[i]], word[j+:1]) = (1, 2, 4, '1');
    assert i == 1;
    assert a[[0]] == 4;
    assert word == '0100';
    return 0;
end;
