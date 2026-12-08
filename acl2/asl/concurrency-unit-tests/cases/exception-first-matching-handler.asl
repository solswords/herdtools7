type Signal of exception {payload: integer};

func main() => integer
begin
    try
        throw Signal {payload = 7};
    catch
        when Signal => return 11;
        when Signal => return 22;
        otherwise => return 33;
    end;
end;
