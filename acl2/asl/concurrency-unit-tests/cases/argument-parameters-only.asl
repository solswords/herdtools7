func size{N}() => integer{N}
begin
    return N;
end;

func main() => integer
begin
    let n = 3;
    return size{n}();
end;
